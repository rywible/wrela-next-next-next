use std::collections::{BTreeMap, BTreeSet};
use std::fmt;

use wrela_ir::{eval_machine_step, EventCall, MachineIr, Value};

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum SeatsPlanKind {
    Reference,
    Bitset,
}

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
#[repr(u32)]
pub enum SeatsEventKind {
    Reserve = 0,
    Release = 1,
}

impl SeatsEventKind {
    pub const ALL: [Self; 2] = [Self::Reserve, Self::Release];

    pub fn event_name(self) -> &'static str {
        match self {
            Self::Reserve => "reserve",
            Self::Release => "release",
        }
    }
}

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
#[repr(u32)]
pub enum SeatsReplyTag {
    Booked = 0,
    Busy = 1,
    Released = 2,
}

impl SeatsReplyTag {
    pub fn from_variant(name: &str) -> Option<Self> {
        match name {
            "Booked" => Some(Self::Booked),
            "Busy" => Some(Self::Busy),
            "Released" => Some(Self::Released),
            _ => None,
        }
    }

    pub fn from_tag(tag: u32) -> Option<Self> {
        match tag {
            0 => Some(Self::Booked),
            1 => Some(Self::Busy),
            2 => Some(Self::Released),
            _ => None,
        }
    }
}

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub struct DecodedSeatsOutput {
    pub next_rep: u32,
    pub reply_tag: u32,
    pub free_mask: u32,
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct SeatsTransitionCase {
    pub mask: u32,
    pub event_kind: SeatsEventKind,
    pub seat: u32,
    pub rep_in: u32,
    pub input_word: u32,
    pub next_mask: u32,
    pub expected_next_rep: u32,
    pub expected_reply: SeatsReplyTag,
    pub expected_free: u32,
    pub expected_output_word: u32,
}

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub struct SeatsMigrationCase {
    pub mask: u32,
    pub input_rep: u32,
    pub expected_output_rep: u32,
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct LowerError {
    pub message: String,
}

impl LowerError {
    pub fn new(msg: impl Into<String>) -> Self {
        Self {
            message: msg.into(),
        }
    }
}

impl fmt::Display for LowerError {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        write!(f, "lower error: {}", self.message)
    }
}

impl std::error::Error for LowerError {}

pub const fn encode_ref_state(mask: u32) -> u32 {
    (mask & 1) | (((mask >> 1) & 1) << 4) | (((mask >> 2) & 1) << 8) | (((mask >> 3) & 1) << 12)
}

pub const fn abs_ref_state(rep: u32) -> u32 {
    (rep & 1) | (((rep >> 4) & 1) << 1) | (((rep >> 8) & 1) << 2) | (((rep >> 12) & 1) << 3)
}

pub const fn is_valid_ref_state(rep: u32) -> bool {
    encode_ref_state(abs_ref_state(rep)) == rep
}

pub const fn encode_bitset_state(mask: u32) -> u32 {
    mask & 0xF
}

pub const fn abs_bitset_state(rep: u32) -> u32 {
    rep & 0xF
}

pub const fn is_valid_bitset_state(rep: u32) -> bool {
    rep < 16
}

pub const fn encode_plan_state(plan: SeatsPlanKind, mask: u32) -> u32 {
    match plan {
        SeatsPlanKind::Reference => encode_ref_state(mask),
        SeatsPlanKind::Bitset => encode_bitset_state(mask),
    }
}

pub const fn abs_plan_state(plan: SeatsPlanKind, rep: u32) -> u32 {
    match plan {
        SeatsPlanKind::Reference => abs_ref_state(rep),
        SeatsPlanKind::Bitset => abs_bitset_state(rep),
    }
}

pub const fn is_valid_plan_state(plan: SeatsPlanKind, rep: u32) -> bool {
    match plan {
        SeatsPlanKind::Reference => is_valid_ref_state(rep),
        SeatsPlanKind::Bitset => is_valid_bitset_state(rep),
    }
}

pub const fn pack_seats_input(rep_state: u32, event_kind: SeatsEventKind, seat: u32) -> u32 {
    (rep_state & 0xFFFF) | ((event_kind as u32) << 16) | ((seat & 3) << 17)
}

pub const fn pack_seats_output(next_rep: u32, reply: SeatsReplyTag, free_mask: u32) -> u32 {
    (next_rep & 0xFFFF) | ((reply as u32) << 16) | ((free_mask & 0xF) << 20)
}

pub const fn decode_seats_output(word: u32) -> DecodedSeatsOutput {
    DecodedSeatsOutput {
        next_rep: word & 0xFFFF,
        reply_tag: (word >> 16) & 0x3,
        free_mask: (word >> 20) & 0xF,
    }
}

fn mask_to_ir_state(mask: u32) -> BTreeMap<String, Value> {
    let mut set = BTreeSet::new();
    for s in 0..4u32 {
        if (mask & (1 << s)) != 0 {
            set.insert(Value::U32(s));
        }
    }
    let mut state = BTreeMap::new();
    state.insert("taken".to_owned(), Value::Set(set));
    state
}

fn ir_set_to_mask(val: &Value) -> Result<u32, LowerError> {
    match val {
        Value::Set(elems) => {
            let mut mask = 0u32;
            for e in elems {
                match e {
                    Value::U32(s) if *s < 4 => mask |= 1 << s,
                    other => {
                        return Err(LowerError::new(format!(
                            "unexpected seat element `{other:?}`"
                        )));
                    }
                }
            }
            Ok(mask)
        }
        other => Err(LowerError::new(format!("expected Set value, got `{other:?}`"))),
    }
}

pub fn seats_spec_step_from_ir(
    ir: &MachineIr,
    mask: u32,
    event_kind: SeatsEventKind,
    seat: u32,
) -> Result<(u32, SeatsReplyTag, u32), LowerError> {
    let state = mask_to_ir_state(mask);
    let call = EventCall {
        name: event_kind.event_name().to_owned(),
        args: vec![Value::U32(seat)],
    };
    let step = eval_machine_step(ir, &state, &call)
        .map_err(|e| LowerError::new(format!("eval Seats IR: {e}")))?;
    let next_mask = ir_set_to_mask(&step.next_state["taken"])?;
    let free_mask = ir_set_to_mask(&step.views["free"])?;
    let reply = match &step.reply {
        Value::Reply(name) => SeatsReplyTag::from_variant(name)
            .ok_or_else(|| LowerError::new(format!("unknown Seats reply `{name}`")))?,
        other => {
            return Err(LowerError::new(format!(
                "expected Reply value, got `{other:?}`"
            )));
        }
    };
    Ok((next_mask, reply, free_mask))
}

pub fn all_128_cases(
    ir: &MachineIr,
    plan: SeatsPlanKind,
) -> Result<Vec<SeatsTransitionCase>, LowerError> {
    let mut out = Vec::with_capacity(128);
    for mask in 0..16u32 {
        let rep_in = encode_plan_state(plan, mask);
        for event_kind in SeatsEventKind::ALL {
            for seat in 0..4u32 {
                let (next_mask, expected_reply, expected_free) =
                    seats_spec_step_from_ir(ir, mask, event_kind, seat)?;
                let expected_next_rep = encode_plan_state(plan, next_mask);
                let input_word = pack_seats_input(rep_in, event_kind, seat);
                let expected_output_word =
                    pack_seats_output(expected_next_rep, expected_reply, expected_free);
                out.push(SeatsTransitionCase {
                    mask,
                    event_kind,
                    seat,
                    rep_in,
                    input_word,
                    next_mask,
                    expected_next_rep,
                    expected_reply,
                    expected_free,
                    expected_output_word,
                });
            }
        }
    }
    Ok(out)
}

pub fn all_16_migration_cases(ref_to_bitset: bool) -> Vec<SeatsMigrationCase> {
    (0..16u32)
        .map(|mask| {
            let (input_rep, expected_output_rep) = if ref_to_bitset {
                (encode_ref_state(mask), encode_bitset_state(mask))
            } else {
                (encode_bitset_state(mask), encode_ref_state(mask))
            };
            SeatsMigrationCase {
                mask,
                input_rep,
                expected_output_rep,
            }
        })
        .collect()
}
