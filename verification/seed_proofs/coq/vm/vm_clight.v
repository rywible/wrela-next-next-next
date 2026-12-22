From Coq Require Import String List ZArith.
From compcert Require Import Coqlib Integers Floats AST Ctypes Cop Clight Clightdefs.
Import Clightdefs.ClightNotations.
Local Open Scope Z_scope.
Local Open Scope string_scope.
Local Open Scope clight_scope.

Module Info.
  Definition version := "3.17".
  Definition build_number := "".
  Definition build_tag := "".
  Definition build_branch := "".
  Definition arch := "x86".
  Definition model := "64".
  Definition abi := "standard".
  Definition bitsize := 64.
  Definition big_endian := false.
  Definition source_file := "core/seed/vm.c".
  Definition normalized := true.
End Info.

Definition __323 : ident := $"_323".
Definition ___builtin_ais_annot : ident := $"__builtin_ais_annot".
Definition ___builtin_annot : ident := $"__builtin_annot".
Definition ___builtin_annot_intval : ident := $"__builtin_annot_intval".
Definition ___builtin_bswap : ident := $"__builtin_bswap".
Definition ___builtin_bswap16 : ident := $"__builtin_bswap16".
Definition ___builtin_bswap32 : ident := $"__builtin_bswap32".
Definition ___builtin_bswap64 : ident := $"__builtin_bswap64".
Definition ___builtin_clz : ident := $"__builtin_clz".
Definition ___builtin_clzl : ident := $"__builtin_clzl".
Definition ___builtin_clzll : ident := $"__builtin_clzll".
Definition ___builtin_ctz : ident := $"__builtin_ctz".
Definition ___builtin_ctzl : ident := $"__builtin_ctzl".
Definition ___builtin_ctzll : ident := $"__builtin_ctzll".
Definition ___builtin_debug : ident := $"__builtin_debug".
Definition ___builtin_expect : ident := $"__builtin_expect".
Definition ___builtin_fabs : ident := $"__builtin_fabs".
Definition ___builtin_fabsf : ident := $"__builtin_fabsf".
Definition ___builtin_fmadd : ident := $"__builtin_fmadd".
Definition ___builtin_fmax : ident := $"__builtin_fmax".
Definition ___builtin_fmin : ident := $"__builtin_fmin".
Definition ___builtin_fmsub : ident := $"__builtin_fmsub".
Definition ___builtin_fnmadd : ident := $"__builtin_fnmadd".
Definition ___builtin_fnmsub : ident := $"__builtin_fnmsub".
Definition ___builtin_fsqrt : ident := $"__builtin_fsqrt".
Definition ___builtin_membar : ident := $"__builtin_membar".
Definition ___builtin_memcpy_aligned : ident := $"__builtin_memcpy_aligned".
Definition ___builtin_read16_reversed : ident := $"__builtin_read16_reversed".
Definition ___builtin_read32_reversed : ident := $"__builtin_read32_reversed".
Definition ___builtin_sel : ident := $"__builtin_sel".
Definition ___builtin_sqrt : ident := $"__builtin_sqrt".
Definition ___builtin_unreachable : ident := $"__builtin_unreachable".
Definition ___builtin_va_arg : ident := $"__builtin_va_arg".
Definition ___builtin_va_copy : ident := $"__builtin_va_copy".
Definition ___builtin_va_end : ident := $"__builtin_va_end".
Definition ___builtin_va_start : ident := $"__builtin_va_start".
Definition ___builtin_write16_reversed : ident := $"__builtin_write16_reversed".
Definition ___builtin_write32_reversed : ident := $"__builtin_write32_reversed".
Definition ___compcert_i64_dtos : ident := $"__compcert_i64_dtos".
Definition ___compcert_i64_dtou : ident := $"__compcert_i64_dtou".
Definition ___compcert_i64_sar : ident := $"__compcert_i64_sar".
Definition ___compcert_i64_sdiv : ident := $"__compcert_i64_sdiv".
Definition ___compcert_i64_shl : ident := $"__compcert_i64_shl".
Definition ___compcert_i64_shr : ident := $"__compcert_i64_shr".
Definition ___compcert_i64_smod : ident := $"__compcert_i64_smod".
Definition ___compcert_i64_smulh : ident := $"__compcert_i64_smulh".
Definition ___compcert_i64_stod : ident := $"__compcert_i64_stod".
Definition ___compcert_i64_stof : ident := $"__compcert_i64_stof".
Definition ___compcert_i64_udiv : ident := $"__compcert_i64_udiv".
Definition ___compcert_i64_umod : ident := $"__compcert_i64_umod".
Definition ___compcert_i64_umulh : ident := $"__compcert_i64_umulh".
Definition ___compcert_i64_utod : ident := $"__compcert_i64_utod".
Definition ___compcert_i64_utof : ident := $"__compcert_i64_utof".
Definition ___compcert_va_composite : ident := $"__compcert_va_composite".
Definition ___compcert_va_float64 : ident := $"__compcert_va_float64".
Definition ___compcert_va_int32 : ident := $"__compcert_va_int32".
Definition ___compcert_va_int64 : ident := $"__compcert_va_int64".
Definition _a : ident := $"a".
Definition _b : ident := $"b".
Definition _code : ident := $"code".
Definition _dst : ident := $"dst".
Definition _ea : ident := $"ea".
Definition _fl : ident := $"fl".
Definition _fuel : ident := $"fuel".
Definition _fuel_used : ident := $"fuel_used".
Definition _imm16 : ident := $"imm16".
Definition _le_rd16 : ident := $"le_rd16".
Definition _le_rd32 : ident := $"le_rd32".
Definition _le_rd64 : ident := $"le_rd64".
Definition _le_wr16 : ident := $"le_wr16".
Definition _le_wr32 : ident := $"le_wr32".
Definition _le_wr64 : ident := $"le_wr64".
Definition _main : ident := $"main".
Definition _mem : ident := $"mem".
Definition _mem_hi : ident := $"mem_hi".
Definition _memset : ident := $"memset".
Definition _n_instrs : ident := $"n_instrs".
Definition _op : ident := $"op".
Definition _out : ident := $"out".
Definition _p : ident := $"p".
Definition _pad : ident := $"pad".
Definition _pc : ident := $"pc".
Definition _reg : ident := $"reg".
Definition _regs : ident := $"regs".
Definition _ro_end : ident := $"ro_end".
Definition _sh : ident := $"sh".
Definition _st : ident := $"st".
Definition _status : ident := $"status".
Definition _trap : ident := $"trap".
Definition _used : ident := $"used".
Definition _v : ident := $"v".
Definition _vm_ret : ident := $"vm_ret".
Definition _vm_run : ident := $"vm_run".
Definition _w : ident := $"w".
Definition _x : ident := $"x".
Definition _y : ident := $"y".
Definition _t'1 : ident := 128%positive.
Definition _t'10 : ident := 137%positive.
Definition _t'11 : ident := 138%positive.
Definition _t'12 : ident := 139%positive.
Definition _t'13 : ident := 140%positive.
Definition _t'14 : ident := 141%positive.
Definition _t'15 : ident := 142%positive.
Definition _t'16 : ident := 143%positive.
Definition _t'17 : ident := 144%positive.
Definition _t'18 : ident := 145%positive.
Definition _t'19 : ident := 146%positive.
Definition _t'2 : ident := 129%positive.
Definition _t'20 : ident := 147%positive.
Definition _t'21 : ident := 148%positive.
Definition _t'22 : ident := 149%positive.
Definition _t'23 : ident := 150%positive.
Definition _t'24 : ident := 151%positive.
Definition _t'25 : ident := 152%positive.
Definition _t'26 : ident := 153%positive.
Definition _t'27 : ident := 154%positive.
Definition _t'28 : ident := 155%positive.
Definition _t'29 : ident := 156%positive.
Definition _t'3 : ident := 130%positive.
Definition _t'30 : ident := 157%positive.
Definition _t'31 : ident := 158%positive.
Definition _t'32 : ident := 159%positive.
Definition _t'33 : ident := 160%positive.
Definition _t'34 : ident := 161%positive.
Definition _t'35 : ident := 162%positive.
Definition _t'36 : ident := 163%positive.
Definition _t'37 : ident := 164%positive.
Definition _t'38 : ident := 165%positive.
Definition _t'39 : ident := 166%positive.
Definition _t'4 : ident := 131%positive.
Definition _t'40 : ident := 167%positive.
Definition _t'41 : ident := 168%positive.
Definition _t'42 : ident := 169%positive.
Definition _t'43 : ident := 170%positive.
Definition _t'44 : ident := 171%positive.
Definition _t'45 : ident := 172%positive.
Definition _t'46 : ident := 173%positive.
Definition _t'47 : ident := 174%positive.
Definition _t'5 : ident := 132%positive.
Definition _t'6 : ident := 133%positive.
Definition _t'7 : ident := 134%positive.
Definition _t'8 : ident := 135%positive.
Definition _t'9 : ident := 136%positive.

Definition f_le_rd16 := {|
  fn_return := tushort;
  fn_callconv := cc_default;
  fn_params := ((_p, (tptr tuchar)) :: nil);
  fn_vars := nil;
  fn_temps := ((_t'2, tuchar) :: (_t'1, tuchar) :: nil);
  fn_body :=
(Ssequence
  (Sset _t'1
    (Ederef
      (Ebinop Oadd (Etempvar _p (tptr tuchar)) (Econst_int (Int.repr 0) tint)
        (tptr tuchar)) tuchar))
  (Ssequence
    (Sset _t'2
      (Ederef
        (Ebinop Oadd (Etempvar _p (tptr tuchar))
          (Econst_int (Int.repr 1) tint) (tptr tuchar)) tuchar))
    (Sreturn (Some (Ecast
                     (Ebinop Oor (Ecast (Etempvar _t'1 tuchar) tushort)
                       (Ebinop Oshl (Ecast (Etempvar _t'2 tuchar) tushort)
                         (Econst_int (Int.repr 8) tuint) tint) tint) tushort)))))
|}.

Definition f_le_rd32 := {|
  fn_return := tuint;
  fn_callconv := cc_default;
  fn_params := ((_p, (tptr tuchar)) :: nil);
  fn_vars := nil;
  fn_temps := ((_t'4, tuchar) :: (_t'3, tuchar) :: (_t'2, tuchar) ::
               (_t'1, tuchar) :: nil);
  fn_body :=
(Ssequence
  (Sset _t'1
    (Ederef
      (Ebinop Oadd (Etempvar _p (tptr tuchar)) (Econst_int (Int.repr 0) tint)
        (tptr tuchar)) tuchar))
  (Ssequence
    (Sset _t'2
      (Ederef
        (Ebinop Oadd (Etempvar _p (tptr tuchar))
          (Econst_int (Int.repr 1) tint) (tptr tuchar)) tuchar))
    (Ssequence
      (Sset _t'3
        (Ederef
          (Ebinop Oadd (Etempvar _p (tptr tuchar))
            (Econst_int (Int.repr 2) tint) (tptr tuchar)) tuchar))
      (Ssequence
        (Sset _t'4
          (Ederef
            (Ebinop Oadd (Etempvar _p (tptr tuchar))
              (Econst_int (Int.repr 3) tint) (tptr tuchar)) tuchar))
        (Sreturn (Some (Ebinop Oor
                         (Ebinop Oor
                           (Ebinop Oor (Ecast (Etempvar _t'1 tuchar) tuint)
                             (Ebinop Oshl
                               (Ecast (Etempvar _t'2 tuchar) tuint)
                               (Econst_int (Int.repr 8) tuint) tuint) tuint)
                           (Ebinop Oshl (Ecast (Etempvar _t'3 tuchar) tuint)
                             (Econst_int (Int.repr 16) tuint) tuint) tuint)
                         (Ebinop Oshl (Ecast (Etempvar _t'4 tuchar) tuint)
                           (Econst_int (Int.repr 24) tuint) tuint) tuint)))))))
|}.

Definition f_le_rd64 := {|
  fn_return := tulong;
  fn_callconv := cc_default;
  fn_params := ((_p, (tptr tuchar)) :: nil);
  fn_vars := nil;
  fn_temps := ((_t'2, tuint) :: (_t'1, tuint) :: nil);
  fn_body :=
(Ssequence
  (Ssequence
    (Scall (Some _t'1)
      (Evar _le_rd32 (Tfunction ((tptr tuchar) :: nil) tuint cc_default))
      ((Etempvar _p (tptr tuchar)) :: nil))
    (Scall (Some _t'2)
      (Evar _le_rd32 (Tfunction ((tptr tuchar) :: nil) tuint cc_default))
      ((Ebinop Oadd (Etempvar _p (tptr tuchar))
         (Econst_int (Int.repr 4) tuint) (tptr tuchar)) :: nil)))
  (Sreturn (Some (Ebinop Oor (Ecast (Etempvar _t'1 tuint) tulong)
                   (Ebinop Oshl (Ecast (Etempvar _t'2 tuint) tulong)
                     (Econst_int (Int.repr 32) tuint) tulong) tulong))))
|}.

Definition f_le_wr16 := {|
  fn_return := tvoid;
  fn_callconv := cc_default;
  fn_params := ((_p, (tptr tuchar)) :: (_v, tushort) :: nil);
  fn_vars := nil;
  fn_temps := nil;
  fn_body :=
(Ssequence
  (Sassign
    (Ederef
      (Ebinop Oadd (Etempvar _p (tptr tuchar)) (Econst_int (Int.repr 0) tint)
        (tptr tuchar)) tuchar)
    (Ecast
      (Ebinop Oand (Etempvar _v tushort) (Econst_int (Int.repr 255) tuint)
        tuint) tuchar))
  (Sassign
    (Ederef
      (Ebinop Oadd (Etempvar _p (tptr tuchar)) (Econst_int (Int.repr 1) tint)
        (tptr tuchar)) tuchar)
    (Ecast
      (Ebinop Oshr (Etempvar _v tushort) (Econst_int (Int.repr 8) tuint)
        tint) tuchar)))
|}.

Definition f_le_wr32 := {|
  fn_return := tvoid;
  fn_callconv := cc_default;
  fn_params := ((_p, (tptr tuchar)) :: (_v, tuint) :: nil);
  fn_vars := nil;
  fn_temps := nil;
  fn_body :=
(Ssequence
  (Sassign
    (Ederef
      (Ebinop Oadd (Etempvar _p (tptr tuchar)) (Econst_int (Int.repr 0) tint)
        (tptr tuchar)) tuchar)
    (Ecast
      (Ebinop Oand (Etempvar _v tuint) (Econst_int (Int.repr 255) tuint)
        tuint) tuchar))
  (Ssequence
    (Sassign
      (Ederef
        (Ebinop Oadd (Etempvar _p (tptr tuchar))
          (Econst_int (Int.repr 1) tint) (tptr tuchar)) tuchar)
      (Ecast
        (Ebinop Oand
          (Ebinop Oshr (Etempvar _v tuint) (Econst_int (Int.repr 8) tuint)
            tuint) (Econst_int (Int.repr 255) tuint) tuint) tuchar))
    (Ssequence
      (Sassign
        (Ederef
          (Ebinop Oadd (Etempvar _p (tptr tuchar))
            (Econst_int (Int.repr 2) tint) (tptr tuchar)) tuchar)
        (Ecast
          (Ebinop Oand
            (Ebinop Oshr (Etempvar _v tuint) (Econst_int (Int.repr 16) tuint)
              tuint) (Econst_int (Int.repr 255) tuint) tuint) tuchar))
      (Sassign
        (Ederef
          (Ebinop Oadd (Etempvar _p (tptr tuchar))
            (Econst_int (Int.repr 3) tint) (tptr tuchar)) tuchar)
        (Ecast
          (Ebinop Oshr (Etempvar _v tuint) (Econst_int (Int.repr 24) tuint)
            tuint) tuchar)))))
|}.

Definition f_le_wr64 := {|
  fn_return := tvoid;
  fn_callconv := cc_default;
  fn_params := ((_p, (tptr tuchar)) :: (_v, tulong) :: nil);
  fn_vars := nil;
  fn_temps := nil;
  fn_body :=
(Ssequence
  (Scall None
    (Evar _le_wr32 (Tfunction ((tptr tuchar) :: tuint :: nil) tvoid
                     cc_default))
    ((Etempvar _p (tptr tuchar)) ::
     (Ecast
       (Ebinop Oand (Etempvar _v tulong) (Econst_int (Int.repr (-1)) tuint)
         tulong) tuint) :: nil))
  (Scall None
    (Evar _le_wr32 (Tfunction ((tptr tuchar) :: tuint :: nil) tvoid
                     cc_default))
    ((Ebinop Oadd (Etempvar _p (tptr tuchar)) (Econst_int (Int.repr 4) tuint)
       (tptr tuchar)) ::
     (Ecast
       (Ebinop Oshr (Etempvar _v tulong) (Econst_int (Int.repr 32) tuint)
         tulong) tuint) :: nil)))
|}.

Definition f_vm_ret := {|
  fn_return := tuint;
  fn_callconv := cc_default;
  fn_params := ((_out, (tptr (Tstruct __323 noattr))) :: (_st, tuint) ::
                (_trap, tuint) :: (_pc, tuint) :: (_used, tulong) :: nil);
  fn_vars := nil;
  fn_temps := nil;
  fn_body :=
(Ssequence
  (Sassign
    (Efield
      (Ederef (Etempvar _out (tptr (Tstruct __323 noattr)))
        (Tstruct __323 noattr)) _status tuint) (Etempvar _st tuint))
  (Ssequence
    (Sassign
      (Efield
        (Ederef (Etempvar _out (tptr (Tstruct __323 noattr)))
          (Tstruct __323 noattr)) _trap tuint) (Etempvar _trap tuint))
    (Ssequence
      (Sassign
        (Efield
          (Ederef (Etempvar _out (tptr (Tstruct __323 noattr)))
            (Tstruct __323 noattr)) _pc tuint) (Etempvar _pc tuint))
      (Ssequence
        (Sassign
          (Efield
            (Ederef (Etempvar _out (tptr (Tstruct __323 noattr)))
              (Tstruct __323 noattr)) _pad tuint)
          (Econst_int (Int.repr 0) tuint))
        (Ssequence
          (Sassign
            (Efield
              (Ederef (Etempvar _out (tptr (Tstruct __323 noattr)))
                (Tstruct __323 noattr)) _fuel_used tulong)
            (Etempvar _used tulong))
          (Sreturn (Some (Etempvar _st tuint))))))))
|}.

Definition f_vm_run := {|
  fn_return := tuint;
  fn_callconv := cc_default;
  fn_params := ((_code, (tptr tuchar)) :: (_n_instrs, tuint) ::
                (_mem, (tptr tuchar)) :: (_ro_end, tuint) ::
                (_fuel, tulong) :: (_mem_hi, (tptr tuint)) ::
                (_out, (tptr (Tstruct __323 noattr))) :: nil);
  fn_vars := ((_regs, (tarray tulong 16)) :: nil);
  fn_temps := ((_fl, tulong) :: (_used, tulong) :: (_pc, tuint) ::
               (_op, tuchar) :: (_dst, tuchar) :: (_a, tuchar) ::
               (_b, tuchar) :: (_imm16, tuint) :: (_reg, tuint) ::
               (_sh, tuint) :: (_v, tulong) :: (_x, tulong) ::
               (_y, tulong) :: (_w, tuint) :: (_ea, tuint) ::
               (_t'33, tuint) :: (_t'32, tint) :: (_t'31, tint) ::
               (_t'30, tuint) :: (_t'29, tuint) :: (_t'28, tuint) ::
               (_t'27, tuint) :: (_t'26, tulong) :: (_t'25, tuint) ::
               (_t'24, tint) :: (_t'23, tuint) :: (_t'22, tuint) ::
               (_t'21, tint) :: (_t'20, tuint) :: (_t'19, tint) ::
               (_t'18, tuint) :: (_t'17, tint) :: (_t'16, tuint) ::
               (_t'15, tuint) :: (_t'14, tuint) :: (_t'13, tuint) ::
               (_t'12, tint) :: (_t'11, tint) :: (_t'10, tuint) ::
               (_t'9, tint) :: (_t'8, tint) :: (_t'7, tuint) ::
               (_t'6, tulong) :: (_t'5, tuint) :: (_t'4, tuint) ::
               (_t'3, tuint) :: (_t'2, tuint) :: (_t'1, tuint) ::
               (_t'47, tuchar) :: (_t'46, tuchar) :: (_t'45, tuchar) ::
               (_t'44, tuchar) :: (_t'43, tulong) :: (_t'42, tulong) ::
               (_t'41, tulong) :: (_t'40, tulong) :: (_t'39, tuchar) ::
               (_t'38, tulong) :: (_t'37, tulong) :: (_t'36, tulong) ::
               (_t'35, tuint) :: (_t'34, tulong) :: nil);
  fn_body :=
(Ssequence
  (Sset _fl (Etempvar _fuel tulong))
  (Ssequence
    (Sset _used (Ecast (Econst_int (Int.repr 0) tuint) tulong))
    (Ssequence
      (Sset _pc (Econst_int (Int.repr 0) tuint))
      (Ssequence
        (Scall None
          (Evar _memset (Tfunction ((tptr tvoid) :: tint :: tulong :: nil)
                          (tptr tvoid) cc_default))
          ((Evar _regs (tarray tulong 16)) ::
           (Econst_int (Int.repr 0) tint) ::
           (Esizeof (tarray tulong 16) tulong) :: nil))
        (Ssequence
          (Sifthenelse (Ebinop Ogt (Etempvar _ro_end tuint)
                         (Econst_int (Int.repr 4194304) tint) tint)
            (Ssequence
              (Scall (Some _t'1)
                (Evar _vm_ret (Tfunction
                                ((tptr (Tstruct __323 noattr)) :: tuint ::
                                 tuint :: tuint :: tulong :: nil) tuint
                                cc_default))
                ((Etempvar _out (tptr (Tstruct __323 noattr))) ::
                 (Econst_int (Int.repr 3) tint) ::
                 (Econst_int (Int.repr 4) tint) ::
                 (Econst_int (Int.repr 0) tuint) ::
                 (Econst_int (Int.repr 0) tuint) :: nil))
              (Sreturn (Some (Etempvar _t'1 tuint))))
            Sskip)
          (Sloop
            (Ssequence
              Sskip
              (Ssequence
                (Sifthenelse (Ebinop Oeq (Etempvar _fl tulong)
                               (Econst_int (Int.repr 0) tuint) tint)
                  (Ssequence
                    (Scall (Some _t'2)
                      (Evar _vm_ret (Tfunction
                                      ((tptr (Tstruct __323 noattr)) ::
                                       tuint :: tuint :: tuint :: tulong ::
                                       nil) tuint cc_default))
                      ((Etempvar _out (tptr (Tstruct __323 noattr))) ::
                       (Econst_int (Int.repr 4) tint) ::
                       (Econst_int (Int.repr 0) tint) ::
                       (Etempvar _pc tuint) :: (Etempvar _used tulong) ::
                       nil))
                    (Sreturn (Some (Etempvar _t'2 tuint))))
                  Sskip)
                (Ssequence
                  (Sifthenelse (Ebinop Oge (Etempvar _pc tuint)
                                 (Etempvar _n_instrs tuint) tint)
                    (Ssequence
                      (Scall (Some _t'3)
                        (Evar _vm_ret (Tfunction
                                        ((tptr (Tstruct __323 noattr)) ::
                                         tuint :: tuint :: tuint :: tulong ::
                                         nil) tuint cc_default))
                        ((Etempvar _out (tptr (Tstruct __323 noattr))) ::
                         (Econst_int (Int.repr 3) tint) ::
                         (Econst_int (Int.repr 1) tint) ::
                         (Etempvar _pc tuint) :: (Etempvar _used tulong) ::
                         nil))
                      (Sreturn (Some (Etempvar _t'3 tuint))))
                    Sskip)
                  (Ssequence
                    (Sset _fl
                      (Ebinop Osub (Etempvar _fl tulong)
                        (Econst_int (Int.repr 1) tint) tulong))
                    (Ssequence
                      (Sset _used
                        (Ebinop Oadd (Etempvar _used tulong)
                          (Econst_int (Int.repr 1) tint) tulong))
                      (Ssequence
                        (Ssequence
                          (Sset _t'47
                            (Ederef
                              (Ebinop Oadd (Etempvar _code (tptr tuchar))
                                (Ebinop Omul (Econst_int (Int.repr 4) tuint)
                                  (Etempvar _pc tuint) tuint) (tptr tuchar))
                              tuchar))
                          (Sset _op (Ecast (Etempvar _t'47 tuchar) tuchar)))
                        (Ssequence
                          (Ssequence
                            (Sset _t'46
                              (Ederef
                                (Ebinop Oadd (Etempvar _code (tptr tuchar))
                                  (Ebinop Oadd
                                    (Ebinop Omul
                                      (Econst_int (Int.repr 4) tuint)
                                      (Etempvar _pc tuint) tuint)
                                    (Econst_int (Int.repr 1) tuint) tuint)
                                  (tptr tuchar)) tuchar))
                            (Sset _dst
                              (Ecast (Etempvar _t'46 tuchar) tuchar)))
                          (Ssequence
                            (Ssequence
                              (Sset _t'45
                                (Ederef
                                  (Ebinop Oadd (Etempvar _code (tptr tuchar))
                                    (Ebinop Oadd
                                      (Ebinop Omul
                                        (Econst_int (Int.repr 4) tuint)
                                        (Etempvar _pc tuint) tuint)
                                      (Econst_int (Int.repr 2) tuint) tuint)
                                    (tptr tuchar)) tuchar))
                              (Sset _a
                                (Ecast (Etempvar _t'45 tuchar) tuchar)))
                            (Ssequence
                              (Ssequence
                                (Sset _t'44
                                  (Ederef
                                    (Ebinop Oadd
                                      (Etempvar _code (tptr tuchar))
                                      (Ebinop Oadd
                                        (Ebinop Omul
                                          (Econst_int (Int.repr 4) tuint)
                                          (Etempvar _pc tuint) tuint)
                                        (Econst_int (Int.repr 3) tuint)
                                        tuint) (tptr tuchar)) tuchar))
                                (Sset _b
                                  (Ecast (Etempvar _t'44 tuchar) tuchar)))
                              (Ssequence
                                (Sset _imm16
                                  (Ebinop Oor
                                    (Ecast (Etempvar _a tuchar) tuint)
                                    (Ebinop Oshl
                                      (Ecast (Etempvar _b tuchar) tuint)
                                      (Econst_int (Int.repr 8) tuint) tuint)
                                    tuint))
                                (Ssequence
                                  (Sifthenelse (Ebinop Oge
                                                 (Etempvar _op tuchar)
                                                 (Econst_int (Int.repr 23) tuint)
                                                 tint)
                                    (Ssequence
                                      (Scall (Some _t'4)
                                        (Evar _vm_ret (Tfunction
                                                        ((tptr (Tstruct __323 noattr)) ::
                                                         tuint :: tuint ::
                                                         tuint :: tulong ::
                                                         nil) tuint
                                                        cc_default))
                                        ((Etempvar _out (tptr (Tstruct __323 noattr))) ::
                                         (Econst_int (Int.repr 3) tint) ::
                                         (Econst_int (Int.repr 2) tint) ::
                                         (Etempvar _pc tuint) ::
                                         (Etempvar _used tulong) :: nil))
                                      (Sreturn (Some (Etempvar _t'4 tuint))))
                                    Sskip)
                                  (Sifthenelse (Ebinop Oeq
                                                 (Etempvar _op tuchar)
                                                 (Econst_int (Int.repr 0) tuint)
                                                 tint)
                                    (Ssequence
                                      (Sset _reg
                                        (Ecast
                                          (Ebinop Oand (Etempvar _dst tuchar)
                                            (Econst_int (Int.repr 15) tuint)
                                            tuint) tuint))
                                      (Ssequence
                                        (Sset _sh
                                          (Ebinop Omul
                                            (Ecast
                                              (Ebinop Oand
                                                (Ebinop Oshr
                                                  (Etempvar _dst tuchar)
                                                  (Econst_int (Int.repr 4) tuint)
                                                  tint)
                                                (Econst_int (Int.repr 3) tuint)
                                                tuint) tuint)
                                            (Econst_int (Int.repr 16) tuint)
                                            tuint))
                                        (Ssequence
                                          (Sset _v
                                            (Ebinop Oshl
                                              (Ecast (Etempvar _imm16 tuint)
                                                tulong) (Etempvar _sh tuint)
                                              tulong))
                                          (Ssequence
                                            (Sifthenelse (Ebinop Oand
                                                           (Etempvar _dst tuchar)
                                                           (Econst_int (Int.repr 128) tuint)
                                                           tuint)
                                              (Ssequence
                                                (Scall (Some _t'5)
                                                  (Evar _vm_ret (Tfunction
                                                                  ((tptr (Tstruct __323 noattr)) ::
                                                                   tuint ::
                                                                   tuint ::
                                                                   tuint ::
                                                                   tulong ::
                                                                   nil) tuint
                                                                  cc_default))
                                                  ((Etempvar _out (tptr (Tstruct __323 noattr))) ::
                                                   (Econst_int (Int.repr 3) tint) ::
                                                   (Econst_int (Int.repr 3) tint) ::
                                                   (Etempvar _pc tuint) ::
                                                   (Etempvar _used tulong) ::
                                                   nil))
                                                (Sreturn (Some (Etempvar _t'5 tuint))))
                                              Sskip)
                                            (Ssequence
                                              (Ssequence
                                                (Sifthenelse (Ebinop Oand
                                                               (Etempvar _dst tuchar)
                                                               (Econst_int (Int.repr 64) tuint)
                                                               tuint)
                                                  (Ssequence
                                                    (Sset _t'43
                                                      (Ederef
                                                        (Ebinop Oadd
                                                          (Evar _regs (tarray tulong 16))
                                                          (Etempvar _reg tuint)
                                                          (tptr tulong))
                                                        tulong))
                                                    (Sset _t'6
                                                      (Ecast
                                                        (Ebinop Oor
                                                          (Ebinop Oand
                                                            (Etempvar _t'43 tulong)
                                                            (Eunop Onotint
                                                              (Ebinop Oshl
                                                                (Ecast
                                                                  (Econst_int (Int.repr 65535) tuint)
                                                                  tulong)
                                                                (Etempvar _sh tuint)
                                                                tulong)
                                                              tulong) tulong)
                                                          (Etempvar _v tulong)
                                                          tulong) tulong)))
                                                  (Sset _t'6
                                                    (Ecast
                                                      (Etempvar _v tulong)
                                                      tulong)))
                                                (Sassign
                                                  (Ederef
                                                    (Ebinop Oadd
                                                      (Evar _regs (tarray tulong 16))
                                                      (Etempvar _reg tuint)
                                                      (tptr tulong)) tulong)
                                                  (Etempvar _t'6 tulong)))
                                              (Sset _pc
                                                (Ebinop Oadd
                                                  (Etempvar _pc tuint)
                                                  (Econst_int (Int.repr 1) tint)
                                                  tuint)))))))
                                    (Sifthenelse (Ebinop Oeq
                                                   (Etempvar _op tuchar)
                                                   (Econst_int (Int.repr 1) tuint)
                                                   tint)
                                      (Ssequence
                                        (Ssequence
                                          (Ssequence
                                            (Sifthenelse (Ebinop Oge
                                                           (Etempvar _dst tuchar)
                                                           (Econst_int (Int.repr 16) tuint)
                                                           tint)
                                              (Sset _t'8
                                                (Econst_int (Int.repr 1) tint))
                                              (Sset _t'8
                                                (Ecast
                                                  (Ebinop Oge
                                                    (Etempvar _a tuchar)
                                                    (Econst_int (Int.repr 16) tuint)
                                                    tint) tbool)))
                                            (Sifthenelse (Etempvar _t'8 tint)
                                              (Sset _t'9
                                                (Econst_int (Int.repr 1) tint))
                                              (Sset _t'9
                                                (Ecast
                                                  (Ebinop One
                                                    (Etempvar _b tuchar)
                                                    (Econst_int (Int.repr 0) tuint)
                                                    tint) tbool))))
                                          (Sifthenelse (Etempvar _t'9 tint)
                                            (Ssequence
                                              (Scall (Some _t'7)
                                                (Evar _vm_ret (Tfunction
                                                                ((tptr (Tstruct __323 noattr)) ::
                                                                 tuint ::
                                                                 tuint ::
                                                                 tuint ::
                                                                 tulong ::
                                                                 nil) tuint
                                                                cc_default))
                                                ((Etempvar _out (tptr (Tstruct __323 noattr))) ::
                                                 (Econst_int (Int.repr 3) tint) ::
                                                 (Econst_int (Int.repr 3) tint) ::
                                                 (Etempvar _pc tuint) ::
                                                 (Etempvar _used tulong) ::
                                                 nil))
                                              (Sreturn (Some (Etempvar _t'7 tuint))))
                                            Sskip))
                                        (Ssequence
                                          (Ssequence
                                            (Sset _t'42
                                              (Ederef
                                                (Ebinop Oadd
                                                  (Evar _regs (tarray tulong 16))
                                                  (Etempvar _a tuchar)
                                                  (tptr tulong)) tulong))
                                            (Sassign
                                              (Ederef
                                                (Ebinop Oadd
                                                  (Evar _regs (tarray tulong 16))
                                                  (Etempvar _dst tuchar)
                                                  (tptr tulong)) tulong)
                                              (Etempvar _t'42 tulong)))
                                          (Sset _pc
                                            (Ebinop Oadd (Etempvar _pc tuint)
                                              (Econst_int (Int.repr 1) tint)
                                              tuint))))
                                      (Sifthenelse (Ebinop Ole
                                                     (Etempvar _op tuchar)
                                                     (Econst_int (Int.repr 13) tuint)
                                                     tint)
                                        (Ssequence
                                          (Ssequence
                                            (Ssequence
                                              (Sifthenelse (Ebinop Oge
                                                             (Etempvar _dst tuchar)
                                                             (Econst_int (Int.repr 16) tuint)
                                                             tint)
                                                (Sset _t'11
                                                  (Econst_int (Int.repr 1) tint))
                                                (Sset _t'11
                                                  (Ecast
                                                    (Ebinop Oge
                                                      (Etempvar _a tuchar)
                                                      (Econst_int (Int.repr 16) tuint)
                                                      tint) tbool)))
                                              (Sifthenelse (Etempvar _t'11 tint)
                                                (Sset _t'12
                                                  (Econst_int (Int.repr 1) tint))
                                                (Sset _t'12
                                                  (Ecast
                                                    (Ebinop Oge
                                                      (Etempvar _b tuchar)
                                                      (Econst_int (Int.repr 16) tuint)
                                                      tint) tbool))))
                                            (Sifthenelse (Etempvar _t'12 tint)
                                              (Ssequence
                                                (Scall (Some _t'10)
                                                  (Evar _vm_ret (Tfunction
                                                                  ((tptr (Tstruct __323 noattr)) ::
                                                                   tuint ::
                                                                   tuint ::
                                                                   tuint ::
                                                                   tulong ::
                                                                   nil) tuint
                                                                  cc_default))
                                                  ((Etempvar _out (tptr (Tstruct __323 noattr))) ::
                                                   (Econst_int (Int.repr 3) tint) ::
                                                   (Econst_int (Int.repr 3) tint) ::
                                                   (Etempvar _pc tuint) ::
                                                   (Etempvar _used tulong) ::
                                                   nil))
                                                (Sreturn (Some (Etempvar _t'10 tuint))))
                                              Sskip))
                                          (Ssequence
                                            (Sset _x
                                              (Ederef
                                                (Ebinop Oadd
                                                  (Evar _regs (tarray tulong 16))
                                                  (Etempvar _a tuchar)
                                                  (tptr tulong)) tulong))
                                            (Ssequence
                                              (Sset _y
                                                (Ederef
                                                  (Ebinop Oadd
                                                    (Evar _regs (tarray tulong 16))
                                                    (Etempvar _b tuchar)
                                                    (tptr tulong)) tulong))
                                              (Ssequence
                                                (Sifthenelse (Ebinop Oeq
                                                               (Etempvar _op tuchar)
                                                               (Econst_int (Int.repr 2) tuint)
                                                               tint)
                                                  (Sassign
                                                    (Ederef
                                                      (Ebinop Oadd
                                                        (Evar _regs (tarray tulong 16))
                                                        (Etempvar _dst tuchar)
                                                        (tptr tulong))
                                                      tulong)
                                                    (Ebinop Oadd
                                                      (Etempvar _x tulong)
                                                      (Etempvar _y tulong)
                                                      tulong))
                                                  (Sifthenelse (Ebinop Oeq
                                                                 (Etempvar _op tuchar)
                                                                 (Econst_int (Int.repr 3) tuint)
                                                                 tint)
                                                    (Sassign
                                                      (Ederef
                                                        (Ebinop Oadd
                                                          (Evar _regs (tarray tulong 16))
                                                          (Etempvar _dst tuchar)
                                                          (tptr tulong))
                                                        tulong)
                                                      (Ebinop Osub
                                                        (Etempvar _x tulong)
                                                        (Etempvar _y tulong)
                                                        tulong))
                                                    (Sifthenelse (Ebinop Oeq
                                                                   (Etempvar _op tuchar)
                                                                   (Econst_int (Int.repr 4) tuint)
                                                                   tint)
                                                      (Sassign
                                                        (Ederef
                                                          (Ebinop Oadd
                                                            (Evar _regs (tarray tulong 16))
                                                            (Etempvar _dst tuchar)
                                                            (tptr tulong))
                                                          tulong)
                                                        (Ebinop Omul
                                                          (Etempvar _x tulong)
                                                          (Etempvar _y tulong)
                                                          tulong))
                                                      (Sifthenelse (Ebinop Oeq
                                                                    (Etempvar _op tuchar)
                                                                    (Econst_int (Int.repr 5) tuint)
                                                                    tint)
                                                        (Ssequence
                                                          (Sifthenelse 
                                                            (Ebinop Oeq
                                                              (Etempvar _y tulong)
                                                              (Econst_int (Int.repr 0) tuint)
                                                              tint)
                                                            (Ssequence
                                                              (Scall (Some _t'13)
                                                                (Evar _vm_ret 
                                                                (Tfunction
                                                                  ((tptr (Tstruct __323 noattr)) ::
                                                                   tuint ::
                                                                   tuint ::
                                                                   tuint ::
                                                                   tulong ::
                                                                   nil) tuint
                                                                  cc_default))
                                                                ((Etempvar _out (tptr (Tstruct __323 noattr))) ::
                                                                 (Econst_int (Int.repr 3) tint) ::
                                                                 (Econst_int (Int.repr 6) tint) ::
                                                                 (Etempvar _pc tuint) ::
                                                                 (Etempvar _used tulong) ::
                                                                 nil))
                                                              (Sreturn (Some (Etempvar _t'13 tuint))))
                                                            Sskip)
                                                          (Sassign
                                                            (Ederef
                                                              (Ebinop Oadd
                                                                (Evar _regs (tarray tulong 16))
                                                                (Etempvar _dst tuchar)
                                                                (tptr tulong))
                                                              tulong)
                                                            (Ebinop Odiv
                                                              (Etempvar _x tulong)
                                                              (Etempvar _y tulong)
                                                              tulong)))
                                                        (Sifthenelse 
                                                          (Ebinop Oeq
                                                            (Etempvar _op tuchar)
                                                            (Econst_int (Int.repr 6) tuint)
                                                            tint)
                                                          (Ssequence
                                                            (Sifthenelse 
                                                              (Ebinop Oeq
                                                                (Etempvar _y tulong)
                                                                (Econst_int (Int.repr 0) tuint)
                                                                tint)
                                                              (Ssequence
                                                                (Scall (Some _t'14)
                                                                  (Evar _vm_ret 
                                                                  (Tfunction
                                                                    ((tptr (Tstruct __323 noattr)) ::
                                                                    tuint ::
                                                                    tuint ::
                                                                    tuint ::
                                                                    tulong ::
                                                                    nil)
                                                                    tuint
                                                                    cc_default))
                                                                  ((Etempvar _out (tptr (Tstruct __323 noattr))) ::
                                                                   (Econst_int (Int.repr 3) tint) ::
                                                                   (Econst_int (Int.repr 6) tint) ::
                                                                   (Etempvar _pc tuint) ::
                                                                   (Etempvar _used tulong) ::
                                                                   nil))
                                                                (Sreturn (Some (Etempvar _t'14 tuint))))
                                                              Sskip)
                                                            (Sassign
                                                              (Ederef
                                                                (Ebinop Oadd
                                                                  (Evar _regs (tarray tulong 16))
                                                                  (Etempvar _dst tuchar)
                                                                  (tptr tulong))
                                                                tulong)
                                                              (Ebinop Omod
                                                                (Etempvar _x tulong)
                                                                (Etempvar _y tulong)
                                                                tulong)))
                                                          (Sifthenelse 
                                                            (Ebinop Oeq
                                                              (Etempvar _op tuchar)
                                                              (Econst_int (Int.repr 7) tuint)
                                                              tint)
                                                            (Sassign
                                                              (Ederef
                                                                (Ebinop Oadd
                                                                  (Evar _regs (tarray tulong 16))
                                                                  (Etempvar _dst tuchar)
                                                                  (tptr tulong))
                                                                tulong)
                                                              (Ebinop Oand
                                                                (Etempvar _x tulong)
                                                                (Etempvar _y tulong)
                                                                tulong))
                                                            (Sifthenelse 
                                                              (Ebinop Oeq
                                                                (Etempvar _op tuchar)
                                                                (Econst_int (Int.repr 8) tuint)
                                                                tint)
                                                              (Sassign
                                                                (Ederef
                                                                  (Ebinop Oadd
                                                                    (Evar _regs (tarray tulong 16))
                                                                    (Etempvar _dst tuchar)
                                                                    (tptr tulong))
                                                                  tulong)
                                                                (Ebinop Oor
                                                                  (Etempvar _x tulong)
                                                                  (Etempvar _y tulong)
                                                                  tulong))
                                                              (Sifthenelse 
                                                                (Ebinop Oeq
                                                                  (Etempvar _op tuchar)
                                                                  (Econst_int (Int.repr 9) tuint)
                                                                  tint)
                                                                (Sassign
                                                                  (Ederef
                                                                    (Ebinop Oadd
                                                                    (Evar _regs (tarray tulong 16))
                                                                    (Etempvar _dst tuchar)
                                                                    (tptr tulong))
                                                                    tulong)
                                                                  (Ebinop Oxor
                                                                    (Etempvar _x tulong)
                                                                    (Etempvar _y tulong)
                                                                    tulong))
                                                                (Sifthenelse 
                                                                  (Ebinop Oeq
                                                                    (Etempvar _op tuchar)
                                                                    (Econst_int (Int.repr 10) tuint)
                                                                    tint)
                                                                  (Sassign
                                                                    (Ederef
                                                                    (Ebinop Oadd
                                                                    (Evar _regs (tarray tulong 16))
                                                                    (Etempvar _dst tuchar)
                                                                    (tptr tulong))
                                                                    tulong)
                                                                    (Ebinop Oshl
                                                                    (Etempvar _x tulong)
                                                                    (Ebinop Oand
                                                                    (Etempvar _y tulong)
                                                                    (Econst_int (Int.repr 63) tuint)
                                                                    tulong)
                                                                    tulong))
                                                                  (Sifthenelse 
                                                                    (Ebinop Oeq
                                                                    (Etempvar _op tuchar)
                                                                    (Econst_int (Int.repr 11) tuint)
                                                                    tint)
                                                                    (Sassign
                                                                    (Ederef
                                                                    (Ebinop Oadd
                                                                    (Evar _regs (tarray tulong 16))
                                                                    (Etempvar _dst tuchar)
                                                                    (tptr tulong))
                                                                    tulong)
                                                                    (Ebinop Oshr
                                                                    (Etempvar _x tulong)
                                                                    (Ebinop Oand
                                                                    (Etempvar _y tulong)
                                                                    (Econst_int (Int.repr 63) tuint)
                                                                    tulong)
                                                                    tulong))
                                                                    (Sifthenelse 
                                                                    (Ebinop Oeq
                                                                    (Etempvar _op tuchar)
                                                                    (Econst_int (Int.repr 12) tuint)
                                                                    tint)
                                                                    (Ssequence
                                                                    (Sifthenelse 
                                                                    (Ebinop Oeq
                                                                    (Etempvar _x tulong)
                                                                    (Etempvar _y tulong)
                                                                    tint)
                                                                    (Sset _t'15
                                                                    (Ecast
                                                                    (Econst_int (Int.repr 1) tuint)
                                                                    tuint))
                                                                    (Sset _t'15
                                                                    (Ecast
                                                                    (Econst_int (Int.repr 0) tuint)
                                                                    tuint)))
                                                                    (Sassign
                                                                    (Ederef
                                                                    (Ebinop Oadd
                                                                    (Evar _regs (tarray tulong 16))
                                                                    (Etempvar _dst tuchar)
                                                                    (tptr tulong))
                                                                    tulong)
                                                                    (Etempvar _t'15 tuint)))
                                                                    (Ssequence
                                                                    (Sifthenelse 
                                                                    (Ebinop Olt
                                                                    (Etempvar _x tulong)
                                                                    (Etempvar _y tulong)
                                                                    tint)
                                                                    (Sset _t'16
                                                                    (Ecast
                                                                    (Econst_int (Int.repr 1) tuint)
                                                                    tuint))
                                                                    (Sset _t'16
                                                                    (Ecast
                                                                    (Econst_int (Int.repr 0) tuint)
                                                                    tuint)))
                                                                    (Sassign
                                                                    (Ederef
                                                                    (Ebinop Oadd
                                                                    (Evar _regs (tarray tulong 16))
                                                                    (Etempvar _dst tuchar)
                                                                    (tptr tulong))
                                                                    tulong)
                                                                    (Etempvar _t'16 tuint))))))))))))))
                                                (Sset _pc
                                                  (Ebinop Oadd
                                                    (Etempvar _pc tuint)
                                                    (Econst_int (Int.repr 1) tint)
                                                    tuint))))))
                                        (Sifthenelse (Ebinop Ole
                                                       (Etempvar _op tuchar)
                                                       (Econst_int (Int.repr 19) tuint)
                                                       tint)
                                          (Ssequence
                                            (Ssequence
                                              (Ssequence
                                                (Sifthenelse (Ebinop Oeq
                                                               (Etempvar _op tuchar)
                                                               (Econst_int (Int.repr 14) tuint)
                                                               tint)
                                                  (Sset _t'17
                                                    (Econst_int (Int.repr 1) tint))
                                                  (Sset _t'17
                                                    (Ecast
                                                      (Ebinop Oeq
                                                        (Etempvar _op tuchar)
                                                        (Econst_int (Int.repr 17) tuint)
                                                        tint) tbool)))
                                                (Sifthenelse (Etempvar _t'17 tint)
                                                  (Sset _t'18
                                                    (Ecast
                                                      (Econst_int (Int.repr 1) tuint)
                                                      tuint))
                                                  (Ssequence
                                                    (Sifthenelse (Ebinop Oeq
                                                                   (Etempvar _op tuchar)
                                                                   (Econst_int (Int.repr 15) tuint)
                                                                   tint)
                                                      (Sset _t'19
                                                        (Econst_int (Int.repr 1) tint))
                                                      (Sset _t'19
                                                        (Ecast
                                                          (Ebinop Oeq
                                                            (Etempvar _op tuchar)
                                                            (Econst_int (Int.repr 18) tuint)
                                                            tint) tbool)))
                                                    (Sifthenelse (Etempvar _t'19 tint)
                                                      (Ssequence
                                                        (Sset _t'18
                                                          (Ecast
                                                            (Econst_int (Int.repr 4) tuint)
                                                            tuint))
                                                        (Sset _t'18
                                                          (Ecast
                                                            (Etempvar _t'18 tuint)
                                                            tuint)))
                                                      (Ssequence
                                                        (Sset _t'18
                                                          (Ecast
                                                            (Econst_int (Int.repr 8) tuint)
                                                            tuint))
                                                        (Sset _t'18
                                                          (Ecast
                                                            (Etempvar _t'18 tuint)
                                                            tuint)))))))
                                              (Sset _w
                                                (Etempvar _t'18 tuint)))
                                            (Ssequence
                                              (Ssequence
                                                (Sifthenelse (Ebinop Oge
                                                               (Etempvar _dst tuchar)
                                                               (Econst_int (Int.repr 16) tuint)
                                                               tint)
                                                  (Sset _t'21
                                                    (Econst_int (Int.repr 1) tint))
                                                  (Sset _t'21
                                                    (Ecast
                                                      (Ebinop Oge
                                                        (Etempvar _a tuchar)
                                                        (Econst_int (Int.repr 16) tuint)
                                                        tint) tbool)))
                                                (Sifthenelse (Etempvar _t'21 tint)
                                                  (Ssequence
                                                    (Scall (Some _t'20)
                                                      (Evar _vm_ret (Tfunction
                                                                    ((tptr (Tstruct __323 noattr)) ::
                                                                    tuint ::
                                                                    tuint ::
                                                                    tuint ::
                                                                    tulong ::
                                                                    nil)
                                                                    tuint
                                                                    cc_default))
                                                      ((Etempvar _out (tptr (Tstruct __323 noattr))) ::
                                                       (Econst_int (Int.repr 3) tint) ::
                                                       (Econst_int (Int.repr 3) tint) ::
                                                       (Etempvar _pc tuint) ::
                                                       (Etempvar _used tulong) ::
                                                       nil))
                                                    (Sreturn (Some (Etempvar _t'20 tuint))))
                                                  Sskip))
                                              (Ssequence
                                                (Ssequence
                                                  (Sset _t'41
                                                    (Ederef
                                                      (Ebinop Oadd
                                                        (Evar _regs (tarray tulong 16))
                                                        (Etempvar _a tuchar)
                                                        (tptr tulong))
                                                      tulong))
                                                  (Sifthenelse (Ebinop Ogt
                                                                 (Etempvar _t'41 tulong)
                                                                 (Ecast
                                                                   (Ebinop Osub
                                                                    (Ebinop Osub
                                                                    (Econst_int (Int.repr 8388608) tint)
                                                                    (Etempvar _w tuint)
                                                                    tuint)
                                                                    (Ecast
                                                                    (Etempvar _b tuchar)
                                                                    tuint)
                                                                    tuint)
                                                                   tulong)
                                                                 tint)
                                                    (Ssequence
                                                      (Scall (Some _t'22)
                                                        (Evar _vm_ret 
                                                        (Tfunction
                                                          ((tptr (Tstruct __323 noattr)) ::
                                                           tuint :: tuint ::
                                                           tuint :: tulong ::
                                                           nil) tuint
                                                          cc_default))
                                                        ((Etempvar _out (tptr (Tstruct __323 noattr))) ::
                                                         (Econst_int (Int.repr 3) tint) ::
                                                         (Econst_int (Int.repr 4) tint) ::
                                                         (Etempvar _pc tuint) ::
                                                         (Etempvar _used tulong) ::
                                                         nil))
                                                      (Sreturn (Some (Etempvar _t'22 tuint))))
                                                    Sskip))
                                                (Ssequence
                                                  (Ssequence
                                                    (Sset _t'40
                                                      (Ederef
                                                        (Ebinop Oadd
                                                          (Evar _regs (tarray tulong 16))
                                                          (Etempvar _a tuchar)
                                                          (tptr tulong))
                                                        tulong))
                                                    (Sset _ea
                                                      (Ebinop Oadd
                                                        (Ecast
                                                          (Etempvar _t'40 tulong)
                                                          tuint)
                                                        (Ecast
                                                          (Etempvar _b tuchar)
                                                          tuint) tuint)))
                                                  (Ssequence
                                                    (Ssequence
                                                      (Sifthenelse (Ebinop Oge
                                                                    (Etempvar _op tuchar)
                                                                    (Econst_int (Int.repr 17) tuint)
                                                                    tint)
                                                        (Sset _t'24
                                                          (Ecast
                                                            (Ebinop Olt
                                                              (Etempvar _ea tuint)
                                                              (Etempvar _ro_end tuint)
                                                              tint) tbool))
                                                        (Sset _t'24
                                                          (Econst_int (Int.repr 0) tint)))
                                                      (Sifthenelse (Etempvar _t'24 tint)
                                                        (Ssequence
                                                          (Scall (Some _t'23)
                                                            (Evar _vm_ret 
                                                            (Tfunction
                                                              ((tptr (Tstruct __323 noattr)) ::
                                                               tuint ::
                                                               tuint ::
                                                               tuint ::
                                                               tulong :: nil)
                                                              tuint
                                                              cc_default))
                                                            ((Etempvar _out (tptr (Tstruct __323 noattr))) ::
                                                             (Econst_int (Int.repr 3) tint) ::
                                                             (Econst_int (Int.repr 5) tint) ::
                                                             (Etempvar _pc tuint) ::
                                                             (Etempvar _used tulong) ::
                                                             nil))
                                                          (Sreturn (Some (Etempvar _t'23 tuint))))
                                                        Sskip))
                                                    (Ssequence
                                                      (Sifthenelse (Ebinop Oeq
                                                                    (Etempvar _op tuchar)
                                                                    (Econst_int (Int.repr 14) tuint)
                                                                    tint)
                                                        (Ssequence
                                                          (Sset _t'39
                                                            (Ederef
                                                              (Ebinop Oadd
                                                                (Etempvar _mem (tptr tuchar))
                                                                (Etempvar _ea tuint)
                                                                (tptr tuchar))
                                                              tuchar))
                                                          (Sassign
                                                            (Ederef
                                                              (Ebinop Oadd
                                                                (Evar _regs (tarray tulong 16))
                                                                (Etempvar _dst tuchar)
                                                                (tptr tulong))
                                                              tulong)
                                                            (Ecast
                                                              (Etempvar _t'39 tuchar)
                                                              tulong)))
                                                        (Sifthenelse 
                                                          (Ebinop Oeq
                                                            (Etempvar _op tuchar)
                                                            (Econst_int (Int.repr 15) tuint)
                                                            tint)
                                                          (Ssequence
                                                            (Scall (Some _t'25)
                                                              (Evar _le_rd32 
                                                              (Tfunction
                                                                ((tptr tuchar) ::
                                                                 nil) tuint
                                                                cc_default))
                                                              ((Ebinop Oadd
                                                                 (Etempvar _mem (tptr tuchar))
                                                                 (Etempvar _ea tuint)
                                                                 (tptr tuchar)) ::
                                                               nil))
                                                            (Sassign
                                                              (Ederef
                                                                (Ebinop Oadd
                                                                  (Evar _regs (tarray tulong 16))
                                                                  (Etempvar _dst tuchar)
                                                                  (tptr tulong))
                                                                tulong)
                                                              (Ecast
                                                                (Etempvar _t'25 tuint)
                                                                tulong)))
                                                          (Sifthenelse 
                                                            (Ebinop Oeq
                                                              (Etempvar _op tuchar)
                                                              (Econst_int (Int.repr 16) tuint)
                                                              tint)
                                                            (Ssequence
                                                              (Scall (Some _t'26)
                                                                (Evar _le_rd64 
                                                                (Tfunction
                                                                  ((tptr tuchar) ::
                                                                   nil)
                                                                  tulong
                                                                  cc_default))
                                                                ((Ebinop Oadd
                                                                   (Etempvar _mem (tptr tuchar))
                                                                   (Etempvar _ea tuint)
                                                                   (tptr tuchar)) ::
                                                                 nil))
                                                              (Sassign
                                                                (Ederef
                                                                  (Ebinop Oadd
                                                                    (Evar _regs (tarray tulong 16))
                                                                    (Etempvar _dst tuchar)
                                                                    (tptr tulong))
                                                                  tulong)
                                                                (Etempvar _t'26 tulong)))
                                                            (Ssequence
                                                              (Sifthenelse 
                                                                (Ebinop Oeq
                                                                  (Etempvar _op tuchar)
                                                                  (Econst_int (Int.repr 17) tuint)
                                                                  tint)
                                                                (Ssequence
                                                                  (Sset _t'38
                                                                    (Ederef
                                                                    (Ebinop Oadd
                                                                    (Evar _regs (tarray tulong 16))
                                                                    (Etempvar _dst tuchar)
                                                                    (tptr tulong))
                                                                    tulong))
                                                                  (Sassign
                                                                    (Ederef
                                                                    (Ebinop Oadd
                                                                    (Etempvar _mem (tptr tuchar))
                                                                    (Etempvar _ea tuint)
                                                                    (tptr tuchar))
                                                                    tuchar)
                                                                    (Ecast
                                                                    (Etempvar _t'38 tulong)
                                                                    tuchar)))
                                                                (Sifthenelse 
                                                                  (Ebinop Oeq
                                                                    (Etempvar _op tuchar)
                                                                    (Econst_int (Int.repr 18) tuint)
                                                                    tint)
                                                                  (Ssequence
                                                                    (Sset _t'37
                                                                    (Ederef
                                                                    (Ebinop Oadd
                                                                    (Evar _regs (tarray tulong 16))
                                                                    (Etempvar _dst tuchar)
                                                                    (tptr tulong))
                                                                    tulong))
                                                                    (Scall None
                                                                    (Evar _le_wr32 
                                                                    (Tfunction
                                                                    ((tptr tuchar) ::
                                                                    tuint ::
                                                                    nil)
                                                                    tvoid
                                                                    cc_default))
                                                                    ((Ebinop Oadd
                                                                    (Etempvar _mem (tptr tuchar))
                                                                    (Etempvar _ea tuint)
                                                                    (tptr tuchar)) ::
                                                                    (Ecast
                                                                    (Etempvar _t'37 tulong)
                                                                    tuint) ::
                                                                    nil)))
                                                                  (Ssequence
                                                                    (Sset _t'36
                                                                    (Ederef
                                                                    (Ebinop Oadd
                                                                    (Evar _regs (tarray tulong 16))
                                                                    (Etempvar _dst tuchar)
                                                                    (tptr tulong))
                                                                    tulong))
                                                                    (Scall None
                                                                    (Evar _le_wr64 
                                                                    (Tfunction
                                                                    ((tptr tuchar) ::
                                                                    tulong ::
                                                                    nil)
                                                                    tvoid
                                                                    cc_default))
                                                                    ((Ebinop Oadd
                                                                    (Etempvar _mem (tptr tuchar))
                                                                    (Etempvar _ea tuint)
                                                                    (tptr tuchar)) ::
                                                                    (Etempvar _t'36 tulong) ::
                                                                    nil)))))
                                                              (Ssequence
                                                                (Sset _t'35
                                                                  (Ederef
                                                                    (Etempvar _mem_hi (tptr tuint))
                                                                    tuint))
                                                                (Sifthenelse 
                                                                  (Ebinop Ogt
                                                                    (Ebinop Oadd
                                                                    (Etempvar _ea tuint)
                                                                    (Etempvar _w tuint)
                                                                    tuint)
                                                                    (Etempvar _t'35 tuint)
                                                                    tint)
                                                                  (Sassign
                                                                    (Ederef
                                                                    (Etempvar _mem_hi (tptr tuint))
                                                                    tuint)
                                                                    (Ebinop Oadd
                                                                    (Etempvar _ea tuint)
                                                                    (Etempvar _w tuint)
                                                                    tuint))
                                                                  Sskip))))))
                                                      (Sset _pc
                                                        (Ebinop Oadd
                                                          (Etempvar _pc tuint)
                                                          (Econst_int (Int.repr 1) tint)
                                                          tuint))))))))
                                          (Sifthenelse (Ebinop Oeq
                                                         (Etempvar _op tuchar)
                                                         (Econst_int (Int.repr 20) tuint)
                                                         tint)
                                            (Ssequence
                                              (Sifthenelse (Ebinop Oge
                                                             (Etempvar _dst tuchar)
                                                             (Econst_int (Int.repr 16) tuint)
                                                             tint)
                                                (Ssequence
                                                  (Scall (Some _t'27)
                                                    (Evar _vm_ret (Tfunction
                                                                    ((tptr (Tstruct __323 noattr)) ::
                                                                    tuint ::
                                                                    tuint ::
                                                                    tuint ::
                                                                    tulong ::
                                                                    nil)
                                                                    tuint
                                                                    cc_default))
                                                    ((Etempvar _out (tptr (Tstruct __323 noattr))) ::
                                                     (Econst_int (Int.repr 3) tint) ::
                                                     (Econst_int (Int.repr 3) tint) ::
                                                     (Etempvar _pc tuint) ::
                                                     (Etempvar _used tulong) ::
                                                     nil))
                                                  (Sreturn (Some (Etempvar _t'27 tuint))))
                                                Sskip)
                                              (Ssequence
                                                (Ssequence
                                                  (Sset _t'34
                                                    (Ederef
                                                      (Ebinop Oadd
                                                        (Evar _regs (tarray tulong 16))
                                                        (Etempvar _dst tuchar)
                                                        (tptr tulong))
                                                      tulong))
                                                  (Sifthenelse (Ebinop Oeq
                                                                 (Etempvar _t'34 tulong)
                                                                 (Econst_int (Int.repr 0) tuint)
                                                                 tint)
                                                    (Sset _t'28
                                                      (Ecast
                                                        (Etempvar _imm16 tuint)
                                                        tuint))
                                                    (Sset _t'28
                                                      (Ecast
                                                        (Ebinop Oadd
                                                          (Etempvar _pc tuint)
                                                          (Econst_int (Int.repr 1) tuint)
                                                          tuint) tuint))))
                                                (Sset _pc
                                                  (Etempvar _t'28 tuint))))
                                            (Sifthenelse (Ebinop Oeq
                                                           (Etempvar _op tuchar)
                                                           (Econst_int (Int.repr 21) tuint)
                                                           tint)
                                              (Ssequence
                                                (Sifthenelse (Ebinop One
                                                               (Etempvar _dst tuchar)
                                                               (Econst_int (Int.repr 0) tuint)
                                                               tint)
                                                  (Ssequence
                                                    (Scall (Some _t'29)
                                                      (Evar _vm_ret (Tfunction
                                                                    ((tptr (Tstruct __323 noattr)) ::
                                                                    tuint ::
                                                                    tuint ::
                                                                    tuint ::
                                                                    tulong ::
                                                                    nil)
                                                                    tuint
                                                                    cc_default))
                                                      ((Etempvar _out (tptr (Tstruct __323 noattr))) ::
                                                       (Econst_int (Int.repr 3) tint) ::
                                                       (Econst_int (Int.repr 3) tint) ::
                                                       (Etempvar _pc tuint) ::
                                                       (Etempvar _used tulong) ::
                                                       nil))
                                                    (Sreturn (Some (Etempvar _t'29 tuint))))
                                                  Sskip)
                                                (Sset _pc
                                                  (Etempvar _imm16 tuint)))
                                              (Ssequence
                                                (Ssequence
                                                  (Ssequence
                                                    (Sifthenelse (Ebinop Ogt
                                                                   (Etempvar _dst tuchar)
                                                                   (Econst_int (Int.repr 2) tuint)
                                                                   tint)
                                                      (Sset _t'31
                                                        (Econst_int (Int.repr 1) tint))
                                                      (Sset _t'31
                                                        (Ecast
                                                          (Ebinop One
                                                            (Etempvar _a tuchar)
                                                            (Econst_int (Int.repr 0) tuint)
                                                            tint) tbool)))
                                                    (Sifthenelse (Etempvar _t'31 tint)
                                                      (Sset _t'32
                                                        (Econst_int (Int.repr 1) tint))
                                                      (Sset _t'32
                                                        (Ecast
                                                          (Ebinop One
                                                            (Etempvar _b tuchar)
                                                            (Econst_int (Int.repr 0) tuint)
                                                            tint) tbool))))
                                                  (Sifthenelse (Etempvar _t'32 tint)
                                                    (Ssequence
                                                      (Scall (Some _t'30)
                                                        (Evar _vm_ret 
                                                        (Tfunction
                                                          ((tptr (Tstruct __323 noattr)) ::
                                                           tuint :: tuint ::
                                                           tuint :: tulong ::
                                                           nil) tuint
                                                          cc_default))
                                                        ((Etempvar _out (tptr (Tstruct __323 noattr))) ::
                                                         (Econst_int (Int.repr 3) tint) ::
                                                         (Econst_int (Int.repr 3) tint) ::
                                                         (Etempvar _pc tuint) ::
                                                         (Etempvar _used tulong) ::
                                                         nil))
                                                      (Sreturn (Some (Etempvar _t'30 tuint))))
                                                    Sskip))
                                                (Ssequence
                                                  (Scall (Some _t'33)
                                                    (Evar _vm_ret (Tfunction
                                                                    ((tptr (Tstruct __323 noattr)) ::
                                                                    tuint ::
                                                                    tuint ::
                                                                    tuint ::
                                                                    tulong ::
                                                                    nil)
                                                                    tuint
                                                                    cc_default))
                                                    ((Etempvar _out (tptr (Tstruct __323 noattr))) ::
                                                     (Ecast
                                                       (Etempvar _dst tuchar)
                                                       tuint) ::
                                                     (Econst_int (Int.repr 0) tint) ::
                                                     (Etempvar _pc tuint) ::
                                                     (Etempvar _used tulong) ::
                                                     nil))
                                                  (Sreturn (Some (Etempvar _t'33 tuint))))))))))))))))))))))
            Sskip))))))
|}.

Definition composites : list composite_definition :=
(Composite __323 Struct
   (Member_plain _status tuint :: Member_plain _trap tuint ::
    Member_plain _pc tuint :: Member_plain _pad tuint ::
    Member_plain _fuel_used tulong :: nil)
   noattr :: nil).

Definition global_definitions : list (ident * globdef fundef type) :=
((___compcert_va_int32,
   Gfun(External (EF_runtime "__compcert_va_int32"
                   (mksignature (AST.Xptr :: nil) AST.Xint cc_default))
     ((tptr tvoid) :: nil) tuint cc_default)) ::
 (___compcert_va_int64,
   Gfun(External (EF_runtime "__compcert_va_int64"
                   (mksignature (AST.Xptr :: nil) AST.Xlong cc_default))
     ((tptr tvoid) :: nil) tulong cc_default)) ::
 (___compcert_va_float64,
   Gfun(External (EF_runtime "__compcert_va_float64"
                   (mksignature (AST.Xptr :: nil) AST.Xfloat cc_default))
     ((tptr tvoid) :: nil) tdouble cc_default)) ::
 (___compcert_va_composite,
   Gfun(External (EF_runtime "__compcert_va_composite"
                   (mksignature (AST.Xptr :: AST.Xlong :: nil) AST.Xptr
                     cc_default)) ((tptr tvoid) :: tulong :: nil)
     (tptr tvoid) cc_default)) ::
 (___compcert_i64_dtos,
   Gfun(External (EF_runtime "__compcert_i64_dtos"
                   (mksignature (AST.Xfloat :: nil) AST.Xlong cc_default))
     (tdouble :: nil) tlong cc_default)) ::
 (___compcert_i64_dtou,
   Gfun(External (EF_runtime "__compcert_i64_dtou"
                   (mksignature (AST.Xfloat :: nil) AST.Xlong cc_default))
     (tdouble :: nil) tulong cc_default)) ::
 (___compcert_i64_stod,
   Gfun(External (EF_runtime "__compcert_i64_stod"
                   (mksignature (AST.Xlong :: nil) AST.Xfloat cc_default))
     (tlong :: nil) tdouble cc_default)) ::
 (___compcert_i64_utod,
   Gfun(External (EF_runtime "__compcert_i64_utod"
                   (mksignature (AST.Xlong :: nil) AST.Xfloat cc_default))
     (tulong :: nil) tdouble cc_default)) ::
 (___compcert_i64_stof,
   Gfun(External (EF_runtime "__compcert_i64_stof"
                   (mksignature (AST.Xlong :: nil) AST.Xsingle cc_default))
     (tlong :: nil) tfloat cc_default)) ::
 (___compcert_i64_utof,
   Gfun(External (EF_runtime "__compcert_i64_utof"
                   (mksignature (AST.Xlong :: nil) AST.Xsingle cc_default))
     (tulong :: nil) tfloat cc_default)) ::
 (___compcert_i64_sdiv,
   Gfun(External (EF_runtime "__compcert_i64_sdiv"
                   (mksignature (AST.Xlong :: AST.Xlong :: nil) AST.Xlong
                     cc_default)) (tlong :: tlong :: nil) tlong cc_default)) ::
 (___compcert_i64_udiv,
   Gfun(External (EF_runtime "__compcert_i64_udiv"
                   (mksignature (AST.Xlong :: AST.Xlong :: nil) AST.Xlong
                     cc_default)) (tulong :: tulong :: nil) tulong
     cc_default)) ::
 (___compcert_i64_smod,
   Gfun(External (EF_runtime "__compcert_i64_smod"
                   (mksignature (AST.Xlong :: AST.Xlong :: nil) AST.Xlong
                     cc_default)) (tlong :: tlong :: nil) tlong cc_default)) ::
 (___compcert_i64_umod,
   Gfun(External (EF_runtime "__compcert_i64_umod"
                   (mksignature (AST.Xlong :: AST.Xlong :: nil) AST.Xlong
                     cc_default)) (tulong :: tulong :: nil) tulong
     cc_default)) ::
 (___compcert_i64_shl,
   Gfun(External (EF_runtime "__compcert_i64_shl"
                   (mksignature (AST.Xlong :: AST.Xint :: nil) AST.Xlong
                     cc_default)) (tlong :: tint :: nil) tlong cc_default)) ::
 (___compcert_i64_shr,
   Gfun(External (EF_runtime "__compcert_i64_shr"
                   (mksignature (AST.Xlong :: AST.Xint :: nil) AST.Xlong
                     cc_default)) (tulong :: tint :: nil) tulong cc_default)) ::
 (___compcert_i64_sar,
   Gfun(External (EF_runtime "__compcert_i64_sar"
                   (mksignature (AST.Xlong :: AST.Xint :: nil) AST.Xlong
                     cc_default)) (tlong :: tint :: nil) tlong cc_default)) ::
 (___compcert_i64_smulh,
   Gfun(External (EF_runtime "__compcert_i64_smulh"
                   (mksignature (AST.Xlong :: AST.Xlong :: nil) AST.Xlong
                     cc_default)) (tlong :: tlong :: nil) tlong cc_default)) ::
 (___compcert_i64_umulh,
   Gfun(External (EF_runtime "__compcert_i64_umulh"
                   (mksignature (AST.Xlong :: AST.Xlong :: nil) AST.Xlong
                     cc_default)) (tulong :: tulong :: nil) tulong
     cc_default)) ::
 (___builtin_ais_annot,
   Gfun(External (EF_builtin "__builtin_ais_annot"
                   (mksignature (AST.Xptr :: nil) AST.Xvoid
                     {|cc_vararg:=(Some 1); cc_unproto:=false; cc_structret:=false|}))
     ((tptr tschar) :: nil) tvoid
     {|cc_vararg:=(Some 1); cc_unproto:=false; cc_structret:=false|})) ::
 (___builtin_bswap64,
   Gfun(External (EF_builtin "__builtin_bswap64"
                   (mksignature (AST.Xlong :: nil) AST.Xlong cc_default))
     (tulong :: nil) tulong cc_default)) ::
 (___builtin_bswap,
   Gfun(External (EF_builtin "__builtin_bswap"
                   (mksignature (AST.Xint :: nil) AST.Xint cc_default))
     (tuint :: nil) tuint cc_default)) ::
 (___builtin_bswap32,
   Gfun(External (EF_builtin "__builtin_bswap32"
                   (mksignature (AST.Xint :: nil) AST.Xint cc_default))
     (tuint :: nil) tuint cc_default)) ::
 (___builtin_bswap16,
   Gfun(External (EF_builtin "__builtin_bswap16"
                   (mksignature (AST.Xint16unsigned :: nil)
                     AST.Xint16unsigned cc_default)) (tushort :: nil) tushort
     cc_default)) ::
 (___builtin_clz,
   Gfun(External (EF_builtin "__builtin_clz"
                   (mksignature (AST.Xint :: nil) AST.Xint cc_default))
     (tuint :: nil) tint cc_default)) ::
 (___builtin_clzl,
   Gfun(External (EF_builtin "__builtin_clzl"
                   (mksignature (AST.Xlong :: nil) AST.Xint cc_default))
     (tulong :: nil) tint cc_default)) ::
 (___builtin_clzll,
   Gfun(External (EF_builtin "__builtin_clzll"
                   (mksignature (AST.Xlong :: nil) AST.Xint cc_default))
     (tulong :: nil) tint cc_default)) ::
 (___builtin_ctz,
   Gfun(External (EF_builtin "__builtin_ctz"
                   (mksignature (AST.Xint :: nil) AST.Xint cc_default))
     (tuint :: nil) tint cc_default)) ::
 (___builtin_ctzl,
   Gfun(External (EF_builtin "__builtin_ctzl"
                   (mksignature (AST.Xlong :: nil) AST.Xint cc_default))
     (tulong :: nil) tint cc_default)) ::
 (___builtin_ctzll,
   Gfun(External (EF_builtin "__builtin_ctzll"
                   (mksignature (AST.Xlong :: nil) AST.Xint cc_default))
     (tulong :: nil) tint cc_default)) ::
 (___builtin_fabs,
   Gfun(External (EF_builtin "__builtin_fabs"
                   (mksignature (AST.Xfloat :: nil) AST.Xfloat cc_default))
     (tdouble :: nil) tdouble cc_default)) ::
 (___builtin_fabsf,
   Gfun(External (EF_builtin "__builtin_fabsf"
                   (mksignature (AST.Xsingle :: nil) AST.Xsingle cc_default))
     (tfloat :: nil) tfloat cc_default)) ::
 (___builtin_fsqrt,
   Gfun(External (EF_builtin "__builtin_fsqrt"
                   (mksignature (AST.Xfloat :: nil) AST.Xfloat cc_default))
     (tdouble :: nil) tdouble cc_default)) ::
 (___builtin_sqrt,
   Gfun(External (EF_builtin "__builtin_sqrt"
                   (mksignature (AST.Xfloat :: nil) AST.Xfloat cc_default))
     (tdouble :: nil) tdouble cc_default)) ::
 (___builtin_memcpy_aligned,
   Gfun(External (EF_builtin "__builtin_memcpy_aligned"
                   (mksignature
                     (AST.Xptr :: AST.Xptr :: AST.Xlong :: AST.Xlong :: nil)
                     AST.Xvoid cc_default))
     ((tptr tvoid) :: (tptr tvoid) :: tulong :: tulong :: nil) tvoid
     cc_default)) ::
 (___builtin_sel,
   Gfun(External (EF_builtin "__builtin_sel"
                   (mksignature (AST.Xbool :: nil) AST.Xvoid
                     {|cc_vararg:=(Some 1); cc_unproto:=false; cc_structret:=false|}))
     (tbool :: nil) tvoid
     {|cc_vararg:=(Some 1); cc_unproto:=false; cc_structret:=false|})) ::
 (___builtin_annot,
   Gfun(External (EF_builtin "__builtin_annot"
                   (mksignature (AST.Xptr :: nil) AST.Xvoid
                     {|cc_vararg:=(Some 1); cc_unproto:=false; cc_structret:=false|}))
     ((tptr tschar) :: nil) tvoid
     {|cc_vararg:=(Some 1); cc_unproto:=false; cc_structret:=false|})) ::
 (___builtin_annot_intval,
   Gfun(External (EF_builtin "__builtin_annot_intval"
                   (mksignature (AST.Xptr :: AST.Xint :: nil) AST.Xint
                     cc_default)) ((tptr tschar) :: tint :: nil) tint
     cc_default)) ::
 (___builtin_membar,
   Gfun(External (EF_builtin "__builtin_membar"
                   (mksignature nil AST.Xvoid cc_default)) nil tvoid
     cc_default)) ::
 (___builtin_va_start,
   Gfun(External (EF_builtin "__builtin_va_start"
                   (mksignature (AST.Xptr :: nil) AST.Xvoid cc_default))
     ((tptr tvoid) :: nil) tvoid cc_default)) ::
 (___builtin_va_arg,
   Gfun(External (EF_builtin "__builtin_va_arg"
                   (mksignature (AST.Xptr :: AST.Xint :: nil) AST.Xvoid
                     cc_default)) ((tptr tvoid) :: tuint :: nil) tvoid
     cc_default)) ::
 (___builtin_va_copy,
   Gfun(External (EF_builtin "__builtin_va_copy"
                   (mksignature (AST.Xptr :: AST.Xptr :: nil) AST.Xvoid
                     cc_default)) ((tptr tvoid) :: (tptr tvoid) :: nil) tvoid
     cc_default)) ::
 (___builtin_va_end,
   Gfun(External (EF_builtin "__builtin_va_end"
                   (mksignature (AST.Xptr :: nil) AST.Xvoid cc_default))
     ((tptr tvoid) :: nil) tvoid cc_default)) ::
 (___builtin_unreachable,
   Gfun(External (EF_builtin "__builtin_unreachable"
                   (mksignature nil AST.Xvoid cc_default)) nil tvoid
     cc_default)) ::
 (___builtin_expect,
   Gfun(External (EF_builtin "__builtin_expect"
                   (mksignature (AST.Xlong :: AST.Xlong :: nil) AST.Xlong
                     cc_default)) (tlong :: tlong :: nil) tlong cc_default)) ::
 (___builtin_fmax,
   Gfun(External (EF_builtin "__builtin_fmax"
                   (mksignature (AST.Xfloat :: AST.Xfloat :: nil) AST.Xfloat
                     cc_default)) (tdouble :: tdouble :: nil) tdouble
     cc_default)) ::
 (___builtin_fmin,
   Gfun(External (EF_builtin "__builtin_fmin"
                   (mksignature (AST.Xfloat :: AST.Xfloat :: nil) AST.Xfloat
                     cc_default)) (tdouble :: tdouble :: nil) tdouble
     cc_default)) ::
 (___builtin_fmadd,
   Gfun(External (EF_builtin "__builtin_fmadd"
                   (mksignature
                     (AST.Xfloat :: AST.Xfloat :: AST.Xfloat :: nil)
                     AST.Xfloat cc_default))
     (tdouble :: tdouble :: tdouble :: nil) tdouble cc_default)) ::
 (___builtin_fmsub,
   Gfun(External (EF_builtin "__builtin_fmsub"
                   (mksignature
                     (AST.Xfloat :: AST.Xfloat :: AST.Xfloat :: nil)
                     AST.Xfloat cc_default))
     (tdouble :: tdouble :: tdouble :: nil) tdouble cc_default)) ::
 (___builtin_fnmadd,
   Gfun(External (EF_builtin "__builtin_fnmadd"
                   (mksignature
                     (AST.Xfloat :: AST.Xfloat :: AST.Xfloat :: nil)
                     AST.Xfloat cc_default))
     (tdouble :: tdouble :: tdouble :: nil) tdouble cc_default)) ::
 (___builtin_fnmsub,
   Gfun(External (EF_builtin "__builtin_fnmsub"
                   (mksignature
                     (AST.Xfloat :: AST.Xfloat :: AST.Xfloat :: nil)
                     AST.Xfloat cc_default))
     (tdouble :: tdouble :: tdouble :: nil) tdouble cc_default)) ::
 (___builtin_read16_reversed,
   Gfun(External (EF_builtin "__builtin_read16_reversed"
                   (mksignature (AST.Xptr :: nil) AST.Xint16unsigned
                     cc_default)) ((tptr tushort) :: nil) tushort
     cc_default)) ::
 (___builtin_read32_reversed,
   Gfun(External (EF_builtin "__builtin_read32_reversed"
                   (mksignature (AST.Xptr :: nil) AST.Xint cc_default))
     ((tptr tuint) :: nil) tuint cc_default)) ::
 (___builtin_write16_reversed,
   Gfun(External (EF_builtin "__builtin_write16_reversed"
                   (mksignature (AST.Xptr :: AST.Xint16unsigned :: nil)
                     AST.Xvoid cc_default))
     ((tptr tushort) :: tushort :: nil) tvoid cc_default)) ::
 (___builtin_write32_reversed,
   Gfun(External (EF_builtin "__builtin_write32_reversed"
                   (mksignature (AST.Xptr :: AST.Xint :: nil) AST.Xvoid
                     cc_default)) ((tptr tuint) :: tuint :: nil) tvoid
     cc_default)) ::
 (___builtin_debug,
   Gfun(External (EF_external "__builtin_debug"
                   (mksignature (AST.Xint :: nil) AST.Xvoid
                     {|cc_vararg:=(Some 1); cc_unproto:=false; cc_structret:=false|}))
     (tint :: nil) tvoid
     {|cc_vararg:=(Some 1); cc_unproto:=false; cc_structret:=false|})) ::
 (_memset,
   Gfun(External (EF_external "memset"
                   (mksignature (AST.Xptr :: AST.Xint :: AST.Xlong :: nil)
                     AST.Xptr cc_default))
     ((tptr tvoid) :: tint :: tulong :: nil) (tptr tvoid) cc_default)) ::
 (_le_rd16, Gfun(Internal f_le_rd16)) ::
 (_le_rd32, Gfun(Internal f_le_rd32)) ::
 (_le_rd64, Gfun(Internal f_le_rd64)) ::
 (_le_wr16, Gfun(Internal f_le_wr16)) ::
 (_le_wr32, Gfun(Internal f_le_wr32)) ::
 (_le_wr64, Gfun(Internal f_le_wr64)) ::
 (_vm_ret, Gfun(Internal f_vm_ret)) :: (_vm_run, Gfun(Internal f_vm_run)) ::
 nil).

Definition public_idents : list ident :=
(_vm_run :: _le_wr64 :: _le_wr32 :: _le_wr16 :: _le_rd64 :: _le_rd32 ::
 _le_rd16 :: _memset :: ___builtin_debug :: ___builtin_write32_reversed ::
 ___builtin_write16_reversed :: ___builtin_read32_reversed ::
 ___builtin_read16_reversed :: ___builtin_fnmsub :: ___builtin_fnmadd ::
 ___builtin_fmsub :: ___builtin_fmadd :: ___builtin_fmin ::
 ___builtin_fmax :: ___builtin_expect :: ___builtin_unreachable ::
 ___builtin_va_end :: ___builtin_va_copy :: ___builtin_va_arg ::
 ___builtin_va_start :: ___builtin_membar :: ___builtin_annot_intval ::
 ___builtin_annot :: ___builtin_sel :: ___builtin_memcpy_aligned ::
 ___builtin_sqrt :: ___builtin_fsqrt :: ___builtin_fabsf ::
 ___builtin_fabs :: ___builtin_ctzll :: ___builtin_ctzl :: ___builtin_ctz ::
 ___builtin_clzll :: ___builtin_clzl :: ___builtin_clz ::
 ___builtin_bswap16 :: ___builtin_bswap32 :: ___builtin_bswap ::
 ___builtin_bswap64 :: ___builtin_ais_annot :: ___compcert_i64_umulh ::
 ___compcert_i64_smulh :: ___compcert_i64_sar :: ___compcert_i64_shr ::
 ___compcert_i64_shl :: ___compcert_i64_umod :: ___compcert_i64_smod ::
 ___compcert_i64_udiv :: ___compcert_i64_sdiv :: ___compcert_i64_utof ::
 ___compcert_i64_stof :: ___compcert_i64_utod :: ___compcert_i64_stod ::
 ___compcert_i64_dtou :: ___compcert_i64_dtos :: ___compcert_va_composite ::
 ___compcert_va_float64 :: ___compcert_va_int64 :: ___compcert_va_int32 ::
 nil).

Definition prog : Clight.program := 
  mkprogram composites global_definitions public_idents _main Logic.I.


