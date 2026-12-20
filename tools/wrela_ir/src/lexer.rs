use std::fmt;

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub struct Span {
    pub start: usize,
    pub end: usize,
    pub line: usize,
    pub col: usize,
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct SourceLocation {
    pub line: usize,
    pub column: usize,
    pub end_line: usize,
    pub end_column: usize,
    pub source_line: String,
}

impl Span {
    pub const ZERO: Self = Self {
        start: 0,
        end: 0,
        line: 1,
        col: 1,
    };

    /// Resolves this byte/line span against `source` into 1-indexed start/end
    /// lines and columns plus the exact starting source line text.
    pub fn resolve_in_source(&self, source: &str) -> SourceLocation {
        let len = source.len();
        let start = self.start.min(len);
        let end = self.end.max(start).min(len);
        let (line, column) = if self.line >= 1 && self.col >= 1 && (start > 0 || self.end > 0) {
            (self.line, self.col)
        } else {
            line_col_at_offset(source, start)
        };
        let (end_line, end_column) = if end > start {
            line_col_at_offset(source, end)
        } else {
            (line, column)
        };
        let source_line = source_line_at(source, line);
        SourceLocation {
            line,
            column,
            end_line,
            end_column,
            source_line,
        }
    }
}

pub fn line_col_at_offset(source: &str, byte_offset: usize) -> (usize, usize) {
    let clamped = byte_offset.min(source.len());
    let mut line = 1usize;
    let mut col = 1usize;
    for &b in &source.as_bytes()[..clamped] {
        if b == b'\n' {
            line += 1;
            col = 1;
        } else {
            col += 1;
        }
    }
    (line, col)
}

pub fn source_line_at(source: &str, line_1_based: usize) -> String {
    if line_1_based == 0 {
        return String::new();
    }
    source
        .lines()
        .nth(line_1_based - 1)
        .unwrap_or("")
        .trim_end_matches('\r')
        .to_owned()
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub enum TokenKind {
    Machine,
    Type,
    State,
    View,
    On,
    Require,
    Else,
    Next,
    Reply,
    Invariant,
    Choose,
    Part,
    Contract,
    Deploy,
    Effect,
    Emit,
    Buffer,
    In,
    And,
    Or,
    Not,
    If,
    For,
    True,
    False,
    Ident(String),
    Int(i64),
    LBrace,
    RBrace,
    LParen,
    RParen,
    LBracket,
    RBracket,
    Colon,
    Semi,
    Comma,
    Dot,
    DotDot,
    Pipe,
    Eq,
    EqEq,
    BangEq,
    Lt,
    Le,
    Gt,
    Ge,
    Plus,
    Minus,
    Star,
    Slash,
    Percent,
    Eof,
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct Token {
    pub kind: TokenKind,
    pub span: Span,
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct LexError {
    pub message: String,
    pub line: usize,
    pub col: usize,
}

impl fmt::Display for LexError {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        write!(f, "lex error at {}:{}: {}", self.line, self.col, self.message)
    }
}

impl std::error::Error for LexError {}

pub fn lex(source: &str) -> Result<Vec<Token>, LexError> {
    let bytes = source.as_bytes();
    let mut pos = 0usize;
    let mut line = 1usize;
    let mut col = 1usize;
    let mut tokens = Vec::new();

    while pos < bytes.len() {
        let b = bytes[pos];
        if b == b' ' || b == b'\t' || b == b'\r' {
            pos += 1;
            col += 1;
            continue;
        }
        if b == b'\n' {
            pos += 1;
            line += 1;
            col = 1;
            continue;
        }
        if b == b'/' && pos + 1 < bytes.len() && bytes[pos + 1] == b'/' {
            pos += 2;
            col += 2;
            while pos < bytes.len() && bytes[pos] != b'\n' {
                pos += 1;
                col += 1;
            }
            continue;
        }
        if b == b'/' && pos + 1 < bytes.len() && bytes[pos + 1] == b'*' {
            let start_line = line;
            let start_col = col;
            pos += 2;
            col += 2;
            let mut closed = false;
            while pos + 1 < bytes.len() {
                if bytes[pos] == b'*' && bytes[pos + 1] == b'/' {
                    pos += 2;
                    col += 2;
                    closed = true;
                    break;
                }
                if bytes[pos] == b'\n' {
                    line += 1;
                    col = 1;
                } else {
                    col += 1;
                }
                pos += 1;
            }
            if !closed {
                return Err(LexError {
                    message: "unterminated block comment".to_owned(),
                    line: start_line,
                    col: start_col,
                });
            }
            continue;
        }

        let start = pos;
        let start_line = line;
        let start_col = col;

        let kind = if b.is_ascii_alphabetic() || b == b'_' {
            pos += 1;
            col += 1;
            while pos < bytes.len() && (bytes[pos].is_ascii_alphanumeric() || bytes[pos] == b'_') {
                pos += 1;
                col += 1;
            }
            let ident = &source[start..pos];
            match ident {
                "machine" => TokenKind::Machine,
                "type" => TokenKind::Type,
                "state" => TokenKind::State,
                "view" => TokenKind::View,
                "on" => TokenKind::On,
                "require" => TokenKind::Require,
                "else" => TokenKind::Else,
                "next" => TokenKind::Next,
                "reply" => TokenKind::Reply,
                "invariant" => TokenKind::Invariant,
                "choose" => TokenKind::Choose,
                "part" => TokenKind::Part,
                "contract" => TokenKind::Contract,
                "deploy" => TokenKind::Deploy,
                "effect" => TokenKind::Effect,
                "emit" => TokenKind::Emit,
                "buffer" => TokenKind::Buffer,
                "in" => TokenKind::In,
                "and" => TokenKind::And,
                "or" => TokenKind::Or,
                "not" => TokenKind::Not,
                "if" => TokenKind::If,
                "for" => TokenKind::For,
                "true" => TokenKind::True,
                "false" => TokenKind::False,
                _ => TokenKind::Ident(ident.to_owned()),
            }
        } else if b.is_ascii_digit() {
            pos += 1;
            col += 1;
            while pos < bytes.len() && (bytes[pos].is_ascii_digit() || bytes[pos] == b'_') {
                pos += 1;
                col += 1;
            }
            let raw: String = source[start..pos].chars().filter(|&c| c != '_').collect();
            let val = raw.parse::<i64>().map_err(|_| LexError {
                message: format!("invalid integer literal `{}`", &source[start..pos]),
                line: start_line,
                col: start_col,
            })?;
            TokenKind::Int(val)
        } else {
            let next = bytes.get(pos + 1).copied();
            match (b, next) {
                (b'.', Some(b'.')) => {
                    pos += 2;
                    col += 2;
                    TokenKind::DotDot
                }
                (b'=', Some(b'=')) => {
                    pos += 2;
                    col += 2;
                    TokenKind::EqEq
                }
                (b'!', Some(b'=')) => {
                    pos += 2;
                    col += 2;
                    TokenKind::BangEq
                }
                (b'<', Some(b'=')) => {
                    pos += 2;
                    col += 2;
                    TokenKind::Le
                }
                (b'>', Some(b'=')) => {
                    pos += 2;
                    col += 2;
                    TokenKind::Ge
                }
                (b'{', _) => {
                    pos += 1;
                    col += 1;
                    TokenKind::LBrace
                }
                (b'}', _) => {
                    pos += 1;
                    col += 1;
                    TokenKind::RBrace
                }
                (b'(', _) => {
                    pos += 1;
                    col += 1;
                    TokenKind::LParen
                }
                (b')', _) => {
                    pos += 1;
                    col += 1;
                    TokenKind::RParen
                }
                (b'[', _) => {
                    pos += 1;
                    col += 1;
                    TokenKind::LBracket
                }
                (b']', _) => {
                    pos += 1;
                    col += 1;
                    TokenKind::RBracket
                }
                (b':', _) => {
                    pos += 1;
                    col += 1;
                    TokenKind::Colon
                }
                (b';', _) => {
                    pos += 1;
                    col += 1;
                    TokenKind::Semi
                }
                (b',', _) => {
                    pos += 1;
                    col += 1;
                    TokenKind::Comma
                }
                (b'.', _) => {
                    pos += 1;
                    col += 1;
                    TokenKind::Dot
                }
                (b'|', _) => {
                    pos += 1;
                    col += 1;
                    TokenKind::Pipe
                }
                (b'=', _) => {
                    pos += 1;
                    col += 1;
                    TokenKind::Eq
                }
                (b'<', _) => {
                    pos += 1;
                    col += 1;
                    TokenKind::Lt
                }
                (b'>', _) => {
                    pos += 1;
                    col += 1;
                    TokenKind::Gt
                }
                (b'+', _) => {
                    pos += 1;
                    col += 1;
                    TokenKind::Plus
                }
                (b'-', _) => {
                    pos += 1;
                    col += 1;
                    TokenKind::Minus
                }
                (b'*', _) => {
                    pos += 1;
                    col += 1;
                    TokenKind::Star
                }
                (b'/', _) => {
                    pos += 1;
                    col += 1;
                    TokenKind::Slash
                }
                (b'%', _) => {
                    pos += 1;
                    col += 1;
                    TokenKind::Percent
                }
                _ => {
                    return Err(LexError {
                        message: format!("unexpected character `{}`", b as char),
                        line: start_line,
                        col: start_col,
                    });
                }
            }
        };

        tokens.push(Token {
            kind,
            span: Span {
                start,
                end: pos,
                line: start_line,
                col: start_col,
            },
        });
    }

    tokens.push(Token {
        kind: TokenKind::Eof,
        span: Span {
            start: pos,
            end: pos,
            line,
            col,
        },
    });
    Ok(tokens)
}
