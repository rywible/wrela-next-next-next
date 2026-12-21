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
  Definition source_file := "core/seed/hash.c".
  Definition normalized := true.
End Info.

Definition _S0 : ident := $"S0".
Definition _S1 : ident := $"S1".
Definition _SHA512_H0 : ident := $"SHA512_H0".
Definition _SHA512_K : ident := $"SHA512_K".
Definition __191 : ident := $"_191".
Definition __193 : ident := $"_193".
Definition __195 : ident := $"_195".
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
Definition _b0 : ident := $"b0".
Definition _b1 : ident := $"b1".
Definition _b2 : ident := $"b2".
Definition _b3 : ident := $"b3".
Definition _b4 : ident := $"b4".
Definition _blk : ident := $"blk".
Definition _buf : ident := $"buf".
Definition _c : ident := $"c".
Definition _ch : ident := $"ch".
Definition _cur : ident := $"cur".
Definition _d : ident := $"d".
Definition _e : ident := $"e".
Definition _f : ident := $"f".
Definition _g : ident := $"g".
Definition _h : ident := $"h".
Definition _hh : ident := $"hh".
Definition _hi : ident := $"hi".
Definition _hv2_final : ident := $"hv2_final".
Definition _hv2_hash : ident := $"hv2_hash".
Definition _hv2_init : ident := $"hv2_init".
Definition _hv2_update : ident := $"hv2_update".
Definition _i : ident := $"i".
Definition _j : ident := $"j".
Definition _k : ident := $"k".
Definition _keccak_f1600 : ident := $"keccak_f1600".
Definition _lfsr : ident := $"lfsr".
Definition _lo : ident := $"lo".
Definition _main : ident := $"main".
Definition _maj : ident := $"maj".
Definition _memcpy : ident := $"memcpy".
Definition _memset : ident := $"memset".
Definition _n : ident := $"n".
Definition _nb : ident := $"nb".
Definition _nx : ident := $"nx".
Definition _ny : ident := $"ny".
Definition _off : ident := $"off".
Definition _out : ident := $"out".
Definition _p : ident := $"p".
Definition _pos : ident := $"pos".
Definition _r : ident := $"r".
Definition _rc : ident := $"rc".
Definition _rd_be64 : ident := $"rd_be64".
Definition _rd_le64_h : ident := $"rd_le64_h".
Definition _rnd : ident := $"rnd".
Definition _s : ident := $"s".
Definition _s0 : ident := $"s0".
Definition _s1 : ident := $"s1".
Definition _s3 : ident := $"s3".
Definition _s512 : ident := $"s512".
Definition _sha3_512_final : ident := $"sha3_512_final".
Definition _sha3_512_init : ident := $"sha3_512_init".
Definition _sha3_512_update : ident := $"sha3_512_update".
Definition _sha512_compress : ident := $"sha512_compress".
Definition _sha512_final : ident := $"sha512_final".
Definition _sha512_init : ident := $"sha512_init".
Definition _sha512_update : ident := $"sha512_update".
Definition _t : ident := $"t".
Definition _t1 : ident := $"t1".
Definition _t2 : ident := $"t2".
Definition _tag : ident := $"tag".
Definition _tag_len : ident := $"tag_len".
Definition _take : ident := $"take".
Definition _tmp : ident := $"tmp".
Definition _v : ident := $"v".
Definition _w : ident := $"w".
Definition _wr_be64 : ident := $"wr_be64".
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
Definition _t'4 : ident := 131%positive.
Definition _t'5 : ident := 132%positive.
Definition _t'6 : ident := 133%positive.
Definition _t'7 : ident := 134%positive.
Definition _t'8 : ident := 135%positive.
Definition _t'9 : ident := 136%positive.

Definition f_rd_be64 := {|
  fn_return := tulong;
  fn_callconv := cc_default;
  fn_params := ((_p, (tptr tuchar)) :: nil);
  fn_vars := nil;
  fn_temps := ((_t'8, tuchar) :: (_t'7, tuchar) :: (_t'6, tuchar) ::
               (_t'5, tuchar) :: (_t'4, tuchar) :: (_t'3, tuchar) ::
               (_t'2, tuchar) :: (_t'1, tuchar) :: nil);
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
        (Ssequence
          (Sset _t'5
            (Ederef
              (Ebinop Oadd (Etempvar _p (tptr tuchar))
                (Econst_int (Int.repr 4) tint) (tptr tuchar)) tuchar))
          (Ssequence
            (Sset _t'6
              (Ederef
                (Ebinop Oadd (Etempvar _p (tptr tuchar))
                  (Econst_int (Int.repr 5) tint) (tptr tuchar)) tuchar))
            (Ssequence
              (Sset _t'7
                (Ederef
                  (Ebinop Oadd (Etempvar _p (tptr tuchar))
                    (Econst_int (Int.repr 6) tint) (tptr tuchar)) tuchar))
              (Ssequence
                (Sset _t'8
                  (Ederef
                    (Ebinop Oadd (Etempvar _p (tptr tuchar))
                      (Econst_int (Int.repr 7) tint) (tptr tuchar)) tuchar))
                (Sreturn (Some (Ebinop Oor
                                 (Ebinop Oor
                                   (Ebinop Oor
                                     (Ebinop Oor
                                       (Ebinop Oor
                                         (Ebinop Oor
                                           (Ebinop Oor
                                             (Ebinop Oshl
                                               (Ecast (Etempvar _t'1 tuchar)
                                                 tulong)
                                               (Econst_int (Int.repr 56) tint)
                                               tulong)
                                             (Ebinop Oshl
                                               (Ecast (Etempvar _t'2 tuchar)
                                                 tulong)
                                               (Econst_int (Int.repr 48) tint)
                                               tulong) tulong)
                                           (Ebinop Oshl
                                             (Ecast (Etempvar _t'3 tuchar)
                                               tulong)
                                             (Econst_int (Int.repr 40) tint)
                                             tulong) tulong)
                                         (Ebinop Oshl
                                           (Ecast (Etempvar _t'4 tuchar)
                                             tulong)
                                           (Econst_int (Int.repr 32) tint)
                                           tulong) tulong)
                                       (Ebinop Oshl
                                         (Ecast (Etempvar _t'5 tuchar)
                                           tulong)
                                         (Econst_int (Int.repr 24) tint)
                                         tulong) tulong)
                                     (Ebinop Oshl
                                       (Ecast (Etempvar _t'6 tuchar) tulong)
                                       (Econst_int (Int.repr 16) tint)
                                       tulong) tulong)
                                   (Ebinop Oshl
                                     (Ecast (Etempvar _t'7 tuchar) tulong)
                                     (Econst_int (Int.repr 8) tint) tulong)
                                   tulong)
                                 (Ecast (Etempvar _t'8 tuchar) tulong)
                                 tulong)))))))))))
|}.

Definition f_rd_le64_h := {|
  fn_return := tulong;
  fn_callconv := cc_default;
  fn_params := ((_p, (tptr tuchar)) :: nil);
  fn_vars := nil;
  fn_temps := ((_t'8, tuchar) :: (_t'7, tuchar) :: (_t'6, tuchar) ::
               (_t'5, tuchar) :: (_t'4, tuchar) :: (_t'3, tuchar) ::
               (_t'2, tuchar) :: (_t'1, tuchar) :: nil);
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
        (Ssequence
          (Sset _t'5
            (Ederef
              (Ebinop Oadd (Etempvar _p (tptr tuchar))
                (Econst_int (Int.repr 4) tint) (tptr tuchar)) tuchar))
          (Ssequence
            (Sset _t'6
              (Ederef
                (Ebinop Oadd (Etempvar _p (tptr tuchar))
                  (Econst_int (Int.repr 5) tint) (tptr tuchar)) tuchar))
            (Ssequence
              (Sset _t'7
                (Ederef
                  (Ebinop Oadd (Etempvar _p (tptr tuchar))
                    (Econst_int (Int.repr 6) tint) (tptr tuchar)) tuchar))
              (Ssequence
                (Sset _t'8
                  (Ederef
                    (Ebinop Oadd (Etempvar _p (tptr tuchar))
                      (Econst_int (Int.repr 7) tint) (tptr tuchar)) tuchar))
                (Sreturn (Some (Ebinop Oor
                                 (Ebinop Oor
                                   (Ebinop Oor
                                     (Ebinop Oor
                                       (Ebinop Oor
                                         (Ebinop Oor
                                           (Ebinop Oor
                                             (Ecast (Etempvar _t'1 tuchar)
                                               tulong)
                                             (Ebinop Oshl
                                               (Ecast (Etempvar _t'2 tuchar)
                                                 tulong)
                                               (Econst_int (Int.repr 8) tint)
                                               tulong) tulong)
                                           (Ebinop Oshl
                                             (Ecast (Etempvar _t'3 tuchar)
                                               tulong)
                                             (Econst_int (Int.repr 16) tint)
                                             tulong) tulong)
                                         (Ebinop Oshl
                                           (Ecast (Etempvar _t'4 tuchar)
                                             tulong)
                                           (Econst_int (Int.repr 24) tint)
                                           tulong) tulong)
                                       (Ebinop Oshl
                                         (Ecast (Etempvar _t'5 tuchar)
                                           tulong)
                                         (Econst_int (Int.repr 32) tint)
                                         tulong) tulong)
                                     (Ebinop Oshl
                                       (Ecast (Etempvar _t'6 tuchar) tulong)
                                       (Econst_int (Int.repr 40) tint)
                                       tulong) tulong)
                                   (Ebinop Oshl
                                     (Ecast (Etempvar _t'7 tuchar) tulong)
                                     (Econst_int (Int.repr 48) tint) tulong)
                                   tulong)
                                 (Ebinop Oshl
                                   (Ecast (Etempvar _t'8 tuchar) tulong)
                                   (Econst_int (Int.repr 56) tint) tulong)
                                 tulong)))))))))))
|}.

Definition f_wr_be64 := {|
  fn_return := tvoid;
  fn_callconv := cc_default;
  fn_params := ((_p, (tptr tuchar)) :: (_v, tulong) :: nil);
  fn_vars := nil;
  fn_temps := ((_i, tuint) :: nil);
  fn_body :=
(Ssequence
  (Sset _i (Econst_int (Int.repr 0) tuint))
  (Sloop
    (Ssequence
      (Sifthenelse (Ebinop Olt (Etempvar _i tuint)
                     (Econst_int (Int.repr 8) tuint) tint)
        Sskip
        Sbreak)
      (Sassign
        (Ederef
          (Ebinop Oadd (Etempvar _p (tptr tuchar)) (Etempvar _i tuint)
            (tptr tuchar)) tuchar)
        (Ecast
          (Ebinop Oshr (Etempvar _v tulong)
            (Ebinop Osub (Econst_int (Int.repr 56) tuint)
              (Ebinop Omul (Econst_int (Int.repr 8) tuint)
                (Etempvar _i tuint) tuint) tuint) tulong) tuchar)))
    (Sset _i
      (Ebinop Oadd (Etempvar _i tuint) (Econst_int (Int.repr 1) tint) tuint))))
|}.

Definition v_SHA512_H0 := {|
  gvar_info := (tarray tulong 8);
  gvar_init := (Init_int64 (Int64.repr 7640891576956012808) ::
                Init_int64 (Int64.repr (-4942790177534073029)) ::
                Init_int64 (Int64.repr 4354685564936845355) ::
                Init_int64 (Int64.repr (-6534734903238641935)) ::
                Init_int64 (Int64.repr 5840696475078001361) ::
                Init_int64 (Int64.repr (-7276294671716946913)) ::
                Init_int64 (Int64.repr 2270897969802886507) ::
                Init_int64 (Int64.repr 6620516959819538809) :: nil);
  gvar_readonly := true;
  gvar_volatile := false
|}.

Definition v_SHA512_K := {|
  gvar_info := (tarray tulong 80);
  gvar_init := (Init_int64 (Int64.repr 4794697086780616226) ::
                Init_int64 (Int64.repr 8158064640168781261) ::
                Init_int64 (Int64.repr (-5349999486874862801)) ::
                Init_int64 (Int64.repr (-1606136188198331460)) ::
                Init_int64 (Int64.repr 4131703408338449720) ::
                Init_int64 (Int64.repr 6480981068601479193) ::
                Init_int64 (Int64.repr (-7908458776815382629)) ::
                Init_int64 (Int64.repr (-6116909921290321640)) ::
                Init_int64 (Int64.repr (-2880145864133508542)) ::
                Init_int64 (Int64.repr 1334009975649890238) ::
                Init_int64 (Int64.repr 2608012711638119052) ::
                Init_int64 (Int64.repr 6128411473006802146) ::
                Init_int64 (Int64.repr 8268148722764581231) ::
                Init_int64 (Int64.repr (-9160688886553864527)) ::
                Init_int64 (Int64.repr (-7215885187991268811)) ::
                Init_int64 (Int64.repr (-4495734319001033068)) ::
                Init_int64 (Int64.repr (-1973867731355612462)) ::
                Init_int64 (Int64.repr (-1171420211273849373)) ::
                Init_int64 (Int64.repr 1135362057144423861) ::
                Init_int64 (Int64.repr 2597628984639134821) ::
                Init_int64 (Int64.repr 3308224258029322869) ::
                Init_int64 (Int64.repr 5365058923640841347) ::
                Init_int64 (Int64.repr 6679025012923562964) ::
                Init_int64 (Int64.repr 8573033837759648693) ::
                Init_int64 (Int64.repr (-7476448914759557205)) ::
                Init_int64 (Int64.repr (-6327057829258317296)) ::
                Init_int64 (Int64.repr (-5763719355590565569)) ::
                Init_int64 (Int64.repr (-4658551843659510044)) ::
                Init_int64 (Int64.repr (-4116276920077217854)) ::
                Init_int64 (Int64.repr (-3051310485924567259)) ::
                Init_int64 (Int64.repr 489312712824947311) ::
                Init_int64 (Int64.repr 1452737877330783856) ::
                Init_int64 (Int64.repr 2861767655752347644) ::
                Init_int64 (Int64.repr 3322285676063803686) ::
                Init_int64 (Int64.repr 5560940570517711597) ::
                Init_int64 (Int64.repr 5996557281743188959) ::
                Init_int64 (Int64.repr 7280758554555802590) ::
                Init_int64 (Int64.repr 8532644243296465576) ::
                Init_int64 (Int64.repr (-9096487096722542874)) ::
                Init_int64 (Int64.repr (-7894198246740708037)) ::
                Init_int64 (Int64.repr (-6719396339535248540)) ::
                Init_int64 (Int64.repr (-6333637450476146687)) ::
                Init_int64 (Int64.repr (-4446306890439682159)) ::
                Init_int64 (Int64.repr (-4076793802049405392)) ::
                Init_int64 (Int64.repr (-3345356375505022440)) ::
                Init_int64 (Int64.repr (-2983346525034927856)) ::
                Init_int64 (Int64.repr (-860691631967231958)) ::
                Init_int64 (Int64.repr 1182934255886127544) ::
                Init_int64 (Int64.repr 1847814050463011016) ::
                Init_int64 (Int64.repr 2177327727835720531) ::
                Init_int64 (Int64.repr 2830643537854262169) ::
                Init_int64 (Int64.repr 3796741975233480872) ::
                Init_int64 (Int64.repr 4115178125766777443) ::
                Init_int64 (Int64.repr 5681478168544905931) ::
                Init_int64 (Int64.repr 6601373596472566643) ::
                Init_int64 (Int64.repr 7507060721942968483) ::
                Init_int64 (Int64.repr 8399075790359081724) ::
                Init_int64 (Int64.repr 8693463985226723168) ::
                Init_int64 (Int64.repr (-8878714635349349518)) ::
                Init_int64 (Int64.repr (-8302665154208450068)) ::
                Init_int64 (Int64.repr (-8016688836872298968)) ::
                Init_int64 (Int64.repr (-6606660893046293015)) ::
                Init_int64 (Int64.repr (-4685533653050689259)) ::
                Init_int64 (Int64.repr (-4147400797238176981)) ::
                Init_int64 (Int64.repr (-3880063495543823972)) ::
                Init_int64 (Int64.repr (-3348786107499101689)) ::
                Init_int64 (Int64.repr (-1523767162380948706)) ::
                Init_int64 (Int64.repr (-757361751448694408)) ::
                Init_int64 (Int64.repr 500013540394364858) ::
                Init_int64 (Int64.repr 748580250866718886) ::
                Init_int64 (Int64.repr 1242879168328830382) ::
                Init_int64 (Int64.repr 1977374033974150939) ::
                Init_int64 (Int64.repr 2944078676154940804) ::
                Init_int64 (Int64.repr 3659926193048069267) ::
                Init_int64 (Int64.repr 4368137639120453308) ::
                Init_int64 (Int64.repr 4836135668995329356) ::
                Init_int64 (Int64.repr 5532061633213252278) ::
                Init_int64 (Int64.repr 6448918945643986474) ::
                Init_int64 (Int64.repr 6902733635092675308) ::
                Init_int64 (Int64.repr 7801388544844847127) :: nil);
  gvar_readonly := true;
  gvar_volatile := false
|}.

Definition f_sha512_compress := {|
  fn_return := tvoid;
  fn_callconv := cc_default;
  fn_params := ((_h, (tptr tulong)) :: (_blk, (tptr tuchar)) :: nil);
  fn_vars := ((_w, (tarray tulong 80)) :: nil);
  fn_temps := ((_a, tulong) :: (_b, tulong) :: (_c, tulong) ::
               (_d, tulong) :: (_e, tulong) :: (_f, tulong) ::
               (_g, tulong) :: (_hh, tulong) :: (_i, tuint) ::
               (_s0, tulong) :: (_s1, tulong) :: (_S1, tulong) ::
               (_ch, tulong) :: (_t1, tulong) :: (_S0, tulong) ::
               (_maj, tulong) :: (_t2, tulong) :: (_t'1, tulong) ::
               (_t'23, tulong) :: (_t'22, tulong) :: (_t'21, tulong) ::
               (_t'20, tulong) :: (_t'19, tulong) :: (_t'18, tulong) ::
               (_t'17, tulong) :: (_t'16, tulong) :: (_t'15, tulong) ::
               (_t'14, tulong) :: (_t'13, tulong) :: (_t'12, tulong) ::
               (_t'11, tulong) :: (_t'10, tulong) :: (_t'9, tulong) ::
               (_t'8, tulong) :: (_t'7, tulong) :: (_t'6, tulong) ::
               (_t'5, tulong) :: (_t'4, tulong) :: (_t'3, tulong) ::
               (_t'2, tulong) :: nil);
  fn_body :=
(Ssequence
  (Ssequence
    (Sset _i (Econst_int (Int.repr 0) tuint))
    (Sloop
      (Ssequence
        (Sifthenelse (Ebinop Olt (Etempvar _i tuint)
                       (Econst_int (Int.repr 16) tuint) tint)
          Sskip
          Sbreak)
        (Ssequence
          (Scall (Some _t'1)
            (Evar _rd_be64 (Tfunction ((tptr tuchar) :: nil) tulong
                             cc_default))
            ((Ebinop Oadd (Etempvar _blk (tptr tuchar))
               (Ebinop Omul (Econst_int (Int.repr 8) tuint)
                 (Etempvar _i tuint) tuint) (tptr tuchar)) :: nil))
          (Sassign
            (Ederef
              (Ebinop Oadd (Evar _w (tarray tulong 80)) (Etempvar _i tuint)
                (tptr tulong)) tulong) (Etempvar _t'1 tulong))))
      (Sset _i
        (Ebinop Oadd (Etempvar _i tuint) (Econst_int (Int.repr 1) tint)
          tuint))))
  (Ssequence
    (Ssequence
      (Sset _i (Econst_int (Int.repr 16) tuint))
      (Sloop
        (Ssequence
          (Sifthenelse (Ebinop Olt (Etempvar _i tuint)
                         (Econst_int (Int.repr 80) tuint) tint)
            Sskip
            Sbreak)
          (Ssequence
            (Ssequence
              (Sset _t'19
                (Ederef
                  (Ebinop Oadd (Evar _w (tarray tulong 80))
                    (Ebinop Osub (Etempvar _i tuint)
                      (Econst_int (Int.repr 15) tuint) tuint) (tptr tulong))
                  tulong))
              (Ssequence
                (Sset _t'20
                  (Ederef
                    (Ebinop Oadd (Evar _w (tarray tulong 80))
                      (Ebinop Osub (Etempvar _i tuint)
                        (Econst_int (Int.repr 15) tuint) tuint)
                      (tptr tulong)) tulong))
                (Ssequence
                  (Sset _t'21
                    (Ederef
                      (Ebinop Oadd (Evar _w (tarray tulong 80))
                        (Ebinop Osub (Etempvar _i tuint)
                          (Econst_int (Int.repr 15) tuint) tuint)
                        (tptr tulong)) tulong))
                  (Ssequence
                    (Sset _t'22
                      (Ederef
                        (Ebinop Oadd (Evar _w (tarray tulong 80))
                          (Ebinop Osub (Etempvar _i tuint)
                            (Econst_int (Int.repr 15) tuint) tuint)
                          (tptr tulong)) tulong))
                    (Ssequence
                      (Sset _t'23
                        (Ederef
                          (Ebinop Oadd (Evar _w (tarray tulong 80))
                            (Ebinop Osub (Etempvar _i tuint)
                              (Econst_int (Int.repr 15) tuint) tuint)
                            (tptr tulong)) tulong))
                      (Sset _s0
                        (Ebinop Oxor
                          (Ebinop Oxor
                            (Ebinop Oor
                              (Ebinop Oshr (Etempvar _t'19 tulong)
                                (Econst_int (Int.repr 1) tuint) tulong)
                              (Ebinop Oshl (Etempvar _t'20 tulong)
                                (Ebinop Osub (Econst_int (Int.repr 64) tuint)
                                  (Econst_int (Int.repr 1) tuint) tuint)
                                tulong) tulong)
                            (Ebinop Oor
                              (Ebinop Oshr (Etempvar _t'21 tulong)
                                (Econst_int (Int.repr 8) tuint) tulong)
                              (Ebinop Oshl (Etempvar _t'22 tulong)
                                (Ebinop Osub (Econst_int (Int.repr 64) tuint)
                                  (Econst_int (Int.repr 8) tuint) tuint)
                                tulong) tulong) tulong)
                          (Ebinop Oshr (Etempvar _t'23 tulong)
                            (Econst_int (Int.repr 7) tuint) tulong) tulong)))))))
            (Ssequence
              (Ssequence
                (Sset _t'14
                  (Ederef
                    (Ebinop Oadd (Evar _w (tarray tulong 80))
                      (Ebinop Osub (Etempvar _i tuint)
                        (Econst_int (Int.repr 2) tuint) tuint) (tptr tulong))
                    tulong))
                (Ssequence
                  (Sset _t'15
                    (Ederef
                      (Ebinop Oadd (Evar _w (tarray tulong 80))
                        (Ebinop Osub (Etempvar _i tuint)
                          (Econst_int (Int.repr 2) tuint) tuint)
                        (tptr tulong)) tulong))
                  (Ssequence
                    (Sset _t'16
                      (Ederef
                        (Ebinop Oadd (Evar _w (tarray tulong 80))
                          (Ebinop Osub (Etempvar _i tuint)
                            (Econst_int (Int.repr 2) tuint) tuint)
                          (tptr tulong)) tulong))
                    (Ssequence
                      (Sset _t'17
                        (Ederef
                          (Ebinop Oadd (Evar _w (tarray tulong 80))
                            (Ebinop Osub (Etempvar _i tuint)
                              (Econst_int (Int.repr 2) tuint) tuint)
                            (tptr tulong)) tulong))
                      (Ssequence
                        (Sset _t'18
                          (Ederef
                            (Ebinop Oadd (Evar _w (tarray tulong 80))
                              (Ebinop Osub (Etempvar _i tuint)
                                (Econst_int (Int.repr 2) tuint) tuint)
                              (tptr tulong)) tulong))
                        (Sset _s1
                          (Ebinop Oxor
                            (Ebinop Oxor
                              (Ebinop Oor
                                (Ebinop Oshr (Etempvar _t'14 tulong)
                                  (Econst_int (Int.repr 19) tuint) tulong)
                                (Ebinop Oshl (Etempvar _t'15 tulong)
                                  (Ebinop Osub
                                    (Econst_int (Int.repr 64) tuint)
                                    (Econst_int (Int.repr 19) tuint) tuint)
                                  tulong) tulong)
                              (Ebinop Oor
                                (Ebinop Oshr (Etempvar _t'16 tulong)
                                  (Econst_int (Int.repr 61) tuint) tulong)
                                (Ebinop Oshl (Etempvar _t'17 tulong)
                                  (Ebinop Osub
                                    (Econst_int (Int.repr 64) tuint)
                                    (Econst_int (Int.repr 61) tuint) tuint)
                                  tulong) tulong) tulong)
                            (Ebinop Oshr (Etempvar _t'18 tulong)
                              (Econst_int (Int.repr 6) tuint) tulong) tulong)))))))
              (Ssequence
                (Sset _t'12
                  (Ederef
                    (Ebinop Oadd (Evar _w (tarray tulong 80))
                      (Ebinop Osub (Etempvar _i tuint)
                        (Econst_int (Int.repr 16) tuint) tuint)
                      (tptr tulong)) tulong))
                (Ssequence
                  (Sset _t'13
                    (Ederef
                      (Ebinop Oadd (Evar _w (tarray tulong 80))
                        (Ebinop Osub (Etempvar _i tuint)
                          (Econst_int (Int.repr 7) tuint) tuint)
                        (tptr tulong)) tulong))
                  (Sassign
                    (Ederef
                      (Ebinop Oadd (Evar _w (tarray tulong 80))
                        (Etempvar _i tuint) (tptr tulong)) tulong)
                    (Ebinop Oadd
                      (Ebinop Oadd
                        (Ebinop Oadd (Etempvar _t'12 tulong)
                          (Etempvar _s0 tulong) tulong)
                        (Etempvar _t'13 tulong) tulong) (Etempvar _s1 tulong)
                      tulong)))))))
        (Sset _i
          (Ebinop Oadd (Etempvar _i tuint) (Econst_int (Int.repr 1) tint)
            tuint))))
    (Ssequence
      (Sset _a
        (Ederef
          (Ebinop Oadd (Etempvar _h (tptr tulong))
            (Econst_int (Int.repr 0) tint) (tptr tulong)) tulong))
      (Ssequence
        (Sset _b
          (Ederef
            (Ebinop Oadd (Etempvar _h (tptr tulong))
              (Econst_int (Int.repr 1) tint) (tptr tulong)) tulong))
        (Ssequence
          (Sset _c
            (Ederef
              (Ebinop Oadd (Etempvar _h (tptr tulong))
                (Econst_int (Int.repr 2) tint) (tptr tulong)) tulong))
          (Ssequence
            (Sset _d
              (Ederef
                (Ebinop Oadd (Etempvar _h (tptr tulong))
                  (Econst_int (Int.repr 3) tint) (tptr tulong)) tulong))
            (Ssequence
              (Sset _e
                (Ederef
                  (Ebinop Oadd (Etempvar _h (tptr tulong))
                    (Econst_int (Int.repr 4) tint) (tptr tulong)) tulong))
              (Ssequence
                (Sset _f
                  (Ederef
                    (Ebinop Oadd (Etempvar _h (tptr tulong))
                      (Econst_int (Int.repr 5) tint) (tptr tulong)) tulong))
                (Ssequence
                  (Sset _g
                    (Ederef
                      (Ebinop Oadd (Etempvar _h (tptr tulong))
                        (Econst_int (Int.repr 6) tint) (tptr tulong)) tulong))
                  (Ssequence
                    (Sset _hh
                      (Ederef
                        (Ebinop Oadd (Etempvar _h (tptr tulong))
                          (Econst_int (Int.repr 7) tint) (tptr tulong))
                        tulong))
                    (Ssequence
                      (Ssequence
                        (Sset _i (Econst_int (Int.repr 0) tuint))
                        (Sloop
                          (Ssequence
                            (Sifthenelse (Ebinop Olt (Etempvar _i tuint)
                                           (Econst_int (Int.repr 80) tuint)
                                           tint)
                              Sskip
                              Sbreak)
                            (Ssequence
                              (Sset _S1
                                (Ebinop Oxor
                                  (Ebinop Oxor
                                    (Ebinop Oor
                                      (Ebinop Oshr (Etempvar _e tulong)
                                        (Econst_int (Int.repr 14) tuint)
                                        tulong)
                                      (Ebinop Oshl (Etempvar _e tulong)
                                        (Ebinop Osub
                                          (Econst_int (Int.repr 64) tuint)
                                          (Econst_int (Int.repr 14) tuint)
                                          tuint) tulong) tulong)
                                    (Ebinop Oor
                                      (Ebinop Oshr (Etempvar _e tulong)
                                        (Econst_int (Int.repr 18) tuint)
                                        tulong)
                                      (Ebinop Oshl (Etempvar _e tulong)
                                        (Ebinop Osub
                                          (Econst_int (Int.repr 64) tuint)
                                          (Econst_int (Int.repr 18) tuint)
                                          tuint) tulong) tulong) tulong)
                                  (Ebinop Oor
                                    (Ebinop Oshr (Etempvar _e tulong)
                                      (Econst_int (Int.repr 41) tuint)
                                      tulong)
                                    (Ebinop Oshl (Etempvar _e tulong)
                                      (Ebinop Osub
                                        (Econst_int (Int.repr 64) tuint)
                                        (Econst_int (Int.repr 41) tuint)
                                        tuint) tulong) tulong) tulong))
                              (Ssequence
                                (Sset _ch
                                  (Ebinop Oxor
                                    (Ebinop Oand (Etempvar _e tulong)
                                      (Etempvar _f tulong) tulong)
                                    (Ebinop Oand
                                      (Eunop Onotint (Etempvar _e tulong)
                                        tulong) (Etempvar _g tulong) tulong)
                                    tulong))
                                (Ssequence
                                  (Ssequence
                                    (Sset _t'10
                                      (Ederef
                                        (Ebinop Oadd
                                          (Evar _SHA512_K (tarray tulong 80))
                                          (Etempvar _i tuint) (tptr tulong))
                                        tulong))
                                    (Ssequence
                                      (Sset _t'11
                                        (Ederef
                                          (Ebinop Oadd
                                            (Evar _w (tarray tulong 80))
                                            (Etempvar _i tuint)
                                            (tptr tulong)) tulong))
                                      (Sset _t1
                                        (Ebinop Oadd
                                          (Ebinop Oadd
                                            (Ebinop Oadd
                                              (Ebinop Oadd
                                                (Etempvar _hh tulong)
                                                (Etempvar _S1 tulong) tulong)
                                              (Etempvar _ch tulong) tulong)
                                            (Etempvar _t'10 tulong) tulong)
                                          (Etempvar _t'11 tulong) tulong))))
                                  (Ssequence
                                    (Sset _S0
                                      (Ebinop Oxor
                                        (Ebinop Oxor
                                          (Ebinop Oor
                                            (Ebinop Oshr (Etempvar _a tulong)
                                              (Econst_int (Int.repr 28) tuint)
                                              tulong)
                                            (Ebinop Oshl (Etempvar _a tulong)
                                              (Ebinop Osub
                                                (Econst_int (Int.repr 64) tuint)
                                                (Econst_int (Int.repr 28) tuint)
                                                tuint) tulong) tulong)
                                          (Ebinop Oor
                                            (Ebinop Oshr (Etempvar _a tulong)
                                              (Econst_int (Int.repr 34) tuint)
                                              tulong)
                                            (Ebinop Oshl (Etempvar _a tulong)
                                              (Ebinop Osub
                                                (Econst_int (Int.repr 64) tuint)
                                                (Econst_int (Int.repr 34) tuint)
                                                tuint) tulong) tulong)
                                          tulong)
                                        (Ebinop Oor
                                          (Ebinop Oshr (Etempvar _a tulong)
                                            (Econst_int (Int.repr 39) tuint)
                                            tulong)
                                          (Ebinop Oshl (Etempvar _a tulong)
                                            (Ebinop Osub
                                              (Econst_int (Int.repr 64) tuint)
                                              (Econst_int (Int.repr 39) tuint)
                                              tuint) tulong) tulong) tulong))
                                    (Ssequence
                                      (Sset _maj
                                        (Ebinop Oxor
                                          (Ebinop Oxor
                                            (Ebinop Oand (Etempvar _a tulong)
                                              (Etempvar _b tulong) tulong)
                                            (Ebinop Oand (Etempvar _a tulong)
                                              (Etempvar _c tulong) tulong)
                                            tulong)
                                          (Ebinop Oand (Etempvar _b tulong)
                                            (Etempvar _c tulong) tulong)
                                          tulong))
                                      (Ssequence
                                        (Sset _t2
                                          (Ebinop Oadd (Etempvar _S0 tulong)
                                            (Etempvar _maj tulong) tulong))
                                        (Ssequence
                                          (Sset _hh (Etempvar _g tulong))
                                          (Ssequence
                                            (Sset _g (Etempvar _f tulong))
                                            (Ssequence
                                              (Sset _f (Etempvar _e tulong))
                                              (Ssequence
                                                (Sset _e
                                                  (Ebinop Oadd
                                                    (Etempvar _d tulong)
                                                    (Etempvar _t1 tulong)
                                                    tulong))
                                                (Ssequence
                                                  (Sset _d
                                                    (Etempvar _c tulong))
                                                  (Ssequence
                                                    (Sset _c
                                                      (Etempvar _b tulong))
                                                    (Ssequence
                                                      (Sset _b
                                                        (Etempvar _a tulong))
                                                      (Sset _a
                                                        (Ebinop Oadd
                                                          (Etempvar _t1 tulong)
                                                          (Etempvar _t2 tulong)
                                                          tulong))))))))))))))))
                          (Sset _i
                            (Ebinop Oadd (Etempvar _i tuint)
                              (Econst_int (Int.repr 1) tint) tuint))))
                      (Ssequence
                        (Ssequence
                          (Sset _t'9
                            (Ederef
                              (Ebinop Oadd (Etempvar _h (tptr tulong))
                                (Econst_int (Int.repr 0) tint) (tptr tulong))
                              tulong))
                          (Sassign
                            (Ederef
                              (Ebinop Oadd (Etempvar _h (tptr tulong))
                                (Econst_int (Int.repr 0) tint) (tptr tulong))
                              tulong)
                            (Ebinop Oadd (Etempvar _t'9 tulong)
                              (Etempvar _a tulong) tulong)))
                        (Ssequence
                          (Ssequence
                            (Sset _t'8
                              (Ederef
                                (Ebinop Oadd (Etempvar _h (tptr tulong))
                                  (Econst_int (Int.repr 1) tint)
                                  (tptr tulong)) tulong))
                            (Sassign
                              (Ederef
                                (Ebinop Oadd (Etempvar _h (tptr tulong))
                                  (Econst_int (Int.repr 1) tint)
                                  (tptr tulong)) tulong)
                              (Ebinop Oadd (Etempvar _t'8 tulong)
                                (Etempvar _b tulong) tulong)))
                          (Ssequence
                            (Ssequence
                              (Sset _t'7
                                (Ederef
                                  (Ebinop Oadd (Etempvar _h (tptr tulong))
                                    (Econst_int (Int.repr 2) tint)
                                    (tptr tulong)) tulong))
                              (Sassign
                                (Ederef
                                  (Ebinop Oadd (Etempvar _h (tptr tulong))
                                    (Econst_int (Int.repr 2) tint)
                                    (tptr tulong)) tulong)
                                (Ebinop Oadd (Etempvar _t'7 tulong)
                                  (Etempvar _c tulong) tulong)))
                            (Ssequence
                              (Ssequence
                                (Sset _t'6
                                  (Ederef
                                    (Ebinop Oadd (Etempvar _h (tptr tulong))
                                      (Econst_int (Int.repr 3) tint)
                                      (tptr tulong)) tulong))
                                (Sassign
                                  (Ederef
                                    (Ebinop Oadd (Etempvar _h (tptr tulong))
                                      (Econst_int (Int.repr 3) tint)
                                      (tptr tulong)) tulong)
                                  (Ebinop Oadd (Etempvar _t'6 tulong)
                                    (Etempvar _d tulong) tulong)))
                              (Ssequence
                                (Ssequence
                                  (Sset _t'5
                                    (Ederef
                                      (Ebinop Oadd
                                        (Etempvar _h (tptr tulong))
                                        (Econst_int (Int.repr 4) tint)
                                        (tptr tulong)) tulong))
                                  (Sassign
                                    (Ederef
                                      (Ebinop Oadd
                                        (Etempvar _h (tptr tulong))
                                        (Econst_int (Int.repr 4) tint)
                                        (tptr tulong)) tulong)
                                    (Ebinop Oadd (Etempvar _t'5 tulong)
                                      (Etempvar _e tulong) tulong)))
                                (Ssequence
                                  (Ssequence
                                    (Sset _t'4
                                      (Ederef
                                        (Ebinop Oadd
                                          (Etempvar _h (tptr tulong))
                                          (Econst_int (Int.repr 5) tint)
                                          (tptr tulong)) tulong))
                                    (Sassign
                                      (Ederef
                                        (Ebinop Oadd
                                          (Etempvar _h (tptr tulong))
                                          (Econst_int (Int.repr 5) tint)
                                          (tptr tulong)) tulong)
                                      (Ebinop Oadd (Etempvar _t'4 tulong)
                                        (Etempvar _f tulong) tulong)))
                                  (Ssequence
                                    (Ssequence
                                      (Sset _t'3
                                        (Ederef
                                          (Ebinop Oadd
                                            (Etempvar _h (tptr tulong))
                                            (Econst_int (Int.repr 6) tint)
                                            (tptr tulong)) tulong))
                                      (Sassign
                                        (Ederef
                                          (Ebinop Oadd
                                            (Etempvar _h (tptr tulong))
                                            (Econst_int (Int.repr 6) tint)
                                            (tptr tulong)) tulong)
                                        (Ebinop Oadd (Etempvar _t'3 tulong)
                                          (Etempvar _g tulong) tulong)))
                                    (Ssequence
                                      (Sset _t'2
                                        (Ederef
                                          (Ebinop Oadd
                                            (Etempvar _h (tptr tulong))
                                            (Econst_int (Int.repr 7) tint)
                                            (tptr tulong)) tulong))
                                      (Sassign
                                        (Ederef
                                          (Ebinop Oadd
                                            (Etempvar _h (tptr tulong))
                                            (Econst_int (Int.repr 7) tint)
                                            (tptr tulong)) tulong)
                                        (Ebinop Oadd (Etempvar _t'2 tulong)
                                          (Etempvar _hh tulong) tulong)))))))))))))))))))))
|}.

Definition f_sha512_init := {|
  fn_return := tvoid;
  fn_callconv := cc_default;
  fn_params := ((_c, (tptr (Tstruct __191 noattr))) :: nil);
  fn_vars := nil;
  fn_temps := nil;
  fn_body :=
(Ssequence
  (Scall None
    (Evar _memcpy (Tfunction ((tptr tvoid) :: (tptr tvoid) :: tulong :: nil)
                    (tptr tvoid) cc_default))
    ((Efield
       (Ederef (Etempvar _c (tptr (Tstruct __191 noattr)))
         (Tstruct __191 noattr)) _h (tarray tulong 8)) ::
     (Evar _SHA512_H0 (tarray tulong 8)) ::
     (Esizeof (tarray tulong 8) tulong) :: nil))
  (Ssequence
    (Sassign
      (Efield
        (Ederef (Etempvar _c (tptr (Tstruct __191 noattr)))
          (Tstruct __191 noattr)) _pos tuint)
      (Econst_int (Int.repr 0) tuint))
    (Sassign
      (Efield
        (Ederef (Etempvar _c (tptr (Tstruct __191 noattr)))
          (Tstruct __191 noattr)) _nb tulong)
      (Econst_int (Int.repr 0) tuint))))
|}.

Definition f_sha512_update := {|
  fn_return := tvoid;
  fn_callconv := cc_default;
  fn_params := ((_c, (tptr (Tstruct __191 noattr))) :: (_p, (tptr tuchar)) ::
                (_n, tuint) :: nil);
  fn_vars := nil;
  fn_temps := ((_off, tuint) :: (_take, tuint) :: (_t'7, tulong) ::
               (_t'6, tuint) :: (_t'5, tuint) :: (_t'4, tuint) ::
               (_t'3, tuint) :: (_t'2, tuint) :: (_t'1, tuint) :: nil);
  fn_body :=
(Ssequence
  (Sset _off (Econst_int (Int.repr 0) tuint))
  (Ssequence
    (Ssequence
      (Sset _t'7
        (Efield
          (Ederef (Etempvar _c (tptr (Tstruct __191 noattr)))
            (Tstruct __191 noattr)) _nb tulong))
      (Sassign
        (Efield
          (Ederef (Etempvar _c (tptr (Tstruct __191 noattr)))
            (Tstruct __191 noattr)) _nb tulong)
        (Ebinop Oadd (Etempvar _t'7 tulong)
          (Ecast (Etempvar _n tuint) tulong) tulong)))
    (Ssequence
      (Ssequence
        (Sset _t'2
          (Efield
            (Ederef (Etempvar _c (tptr (Tstruct __191 noattr)))
              (Tstruct __191 noattr)) _pos tuint))
        (Sifthenelse (Ebinop Ogt (Etempvar _t'2 tuint)
                       (Econst_int (Int.repr 0) tuint) tint)
          (Ssequence
            (Ssequence
              (Sset _t'6
                (Efield
                  (Ederef (Etempvar _c (tptr (Tstruct __191 noattr)))
                    (Tstruct __191 noattr)) _pos tuint))
              (Sset _take
                (Ebinop Osub (Econst_int (Int.repr 128) tuint)
                  (Etempvar _t'6 tuint) tuint)))
            (Ssequence
              (Sifthenelse (Ebinop Ogt (Etempvar _take tuint)
                             (Etempvar _n tuint) tint)
                (Sset _take (Etempvar _n tuint))
                Sskip)
              (Ssequence
                (Ssequence
                  (Sset _t'5
                    (Efield
                      (Ederef (Etempvar _c (tptr (Tstruct __191 noattr)))
                        (Tstruct __191 noattr)) _pos tuint))
                  (Scall None
                    (Evar _memcpy (Tfunction
                                    ((tptr tvoid) :: (tptr tvoid) ::
                                     tulong :: nil) (tptr tvoid) cc_default))
                    ((Ebinop Oadd
                       (Efield
                         (Ederef (Etempvar _c (tptr (Tstruct __191 noattr)))
                           (Tstruct __191 noattr)) _buf (tarray tuchar 128))
                       (Etempvar _t'5 tuint) (tptr tuchar)) ::
                     (Etempvar _p (tptr tuchar)) :: (Etempvar _take tuint) ::
                     nil)))
                (Ssequence
                  (Ssequence
                    (Sset _t'4
                      (Efield
                        (Ederef (Etempvar _c (tptr (Tstruct __191 noattr)))
                          (Tstruct __191 noattr)) _pos tuint))
                    (Sassign
                      (Efield
                        (Ederef (Etempvar _c (tptr (Tstruct __191 noattr)))
                          (Tstruct __191 noattr)) _pos tuint)
                      (Ebinop Oadd (Etempvar _t'4 tuint)
                        (Etempvar _take tuint) tuint)))
                  (Ssequence
                    (Sset _off
                      (Ebinop Oadd (Etempvar _off tuint)
                        (Etempvar _take tuint) tuint))
                    (Ssequence
                      (Sset _t'3
                        (Efield
                          (Ederef (Etempvar _c (tptr (Tstruct __191 noattr)))
                            (Tstruct __191 noattr)) _pos tuint))
                      (Sifthenelse (Ebinop Oeq (Etempvar _t'3 tuint)
                                     (Econst_int (Int.repr 128) tuint) tint)
                        (Ssequence
                          (Scall None
                            (Evar _sha512_compress (Tfunction
                                                     ((tptr tulong) ::
                                                      (tptr tuchar) :: nil)
                                                     tvoid cc_default))
                            ((Efield
                               (Ederef
                                 (Etempvar _c (tptr (Tstruct __191 noattr)))
                                 (Tstruct __191 noattr)) _h
                               (tarray tulong 8)) ::
                             (Efield
                               (Ederef
                                 (Etempvar _c (tptr (Tstruct __191 noattr)))
                                 (Tstruct __191 noattr)) _buf
                               (tarray tuchar 128)) :: nil))
                          (Sassign
                            (Efield
                              (Ederef
                                (Etempvar _c (tptr (Tstruct __191 noattr)))
                                (Tstruct __191 noattr)) _pos tuint)
                            (Econst_int (Int.repr 0) tuint)))
                        Sskip)))))))
          Sskip))
      (Ssequence
        (Swhile
          (Ebinop Oge
            (Ebinop Osub (Etempvar _n tuint) (Etempvar _off tuint) tuint)
            (Econst_int (Int.repr 128) tuint) tint)
          (Ssequence
            (Scall None
              (Evar _sha512_compress (Tfunction
                                       ((tptr tulong) :: (tptr tuchar) ::
                                        nil) tvoid cc_default))
              ((Efield
                 (Ederef (Etempvar _c (tptr (Tstruct __191 noattr)))
                   (Tstruct __191 noattr)) _h (tarray tulong 8)) ::
               (Ebinop Oadd (Etempvar _p (tptr tuchar)) (Etempvar _off tuint)
                 (tptr tuchar)) :: nil))
            (Sset _off
              (Ebinop Oadd (Etempvar _off tuint)
                (Econst_int (Int.repr 128) tuint) tuint))))
        (Sifthenelse (Ebinop Olt (Etempvar _off tuint) (Etempvar _n tuint)
                       tint)
          (Ssequence
            (Sassign
              (Efield
                (Ederef (Etempvar _c (tptr (Tstruct __191 noattr)))
                  (Tstruct __191 noattr)) _pos tuint)
              (Ebinop Osub (Etempvar _n tuint) (Etempvar _off tuint) tuint))
            (Ssequence
              (Sset _t'1
                (Efield
                  (Ederef (Etempvar _c (tptr (Tstruct __191 noattr)))
                    (Tstruct __191 noattr)) _pos tuint))
              (Scall None
                (Evar _memcpy (Tfunction
                                ((tptr tvoid) :: (tptr tvoid) :: tulong ::
                                 nil) (tptr tvoid) cc_default))
                ((Efield
                   (Ederef (Etempvar _c (tptr (Tstruct __191 noattr)))
                     (Tstruct __191 noattr)) _buf (tarray tuchar 128)) ::
                 (Ebinop Oadd (Etempvar _p (tptr tuchar))
                   (Etempvar _off tuint) (tptr tuchar)) ::
                 (Etempvar _t'1 tuint) :: nil))))
          Sskip)))))
|}.

Definition f_sha512_final := {|
  fn_return := tvoid;
  fn_callconv := cc_default;
  fn_params := ((_c, (tptr (Tstruct __191 noattr))) ::
                (_out, (tptr tuchar)) :: nil);
  fn_vars := nil;
  fn_temps := ((_hi, tulong) :: (_lo, tulong) :: (_i, tuint) ::
               (_t'1, tuint) :: (_t'9, tulong) :: (_t'8, tulong) ::
               (_t'7, tuint) :: (_t'6, tuint) :: (_t'5, tuint) ::
               (_t'4, tuint) :: (_t'3, tuint) :: (_t'2, tulong) :: nil);
  fn_body :=
(Ssequence
  (Ssequence
    (Sset _t'9
      (Efield
        (Ederef (Etempvar _c (tptr (Tstruct __191 noattr)))
          (Tstruct __191 noattr)) _nb tulong))
    (Sset _hi
      (Ebinop Oshr (Etempvar _t'9 tulong) (Econst_int (Int.repr 61) tuint)
        tulong)))
  (Ssequence
    (Ssequence
      (Sset _t'8
        (Efield
          (Ederef (Etempvar _c (tptr (Tstruct __191 noattr)))
            (Tstruct __191 noattr)) _nb tulong))
      (Sset _lo
        (Ebinop Oshl (Etempvar _t'8 tulong) (Econst_int (Int.repr 3) tuint)
          tulong)))
    (Ssequence
      (Ssequence
        (Ssequence
          (Sset _t'1
            (Efield
              (Ederef (Etempvar _c (tptr (Tstruct __191 noattr)))
                (Tstruct __191 noattr)) _pos tuint))
          (Sassign
            (Efield
              (Ederef (Etempvar _c (tptr (Tstruct __191 noattr)))
                (Tstruct __191 noattr)) _pos tuint)
            (Ebinop Oadd (Etempvar _t'1 tuint) (Econst_int (Int.repr 1) tint)
              tuint)))
        (Sassign
          (Ederef
            (Ebinop Oadd
              (Efield
                (Ederef (Etempvar _c (tptr (Tstruct __191 noattr)))
                  (Tstruct __191 noattr)) _buf (tarray tuchar 128))
              (Etempvar _t'1 tuint) (tptr tuchar)) tuchar)
          (Econst_int (Int.repr 128) tuint)))
      (Ssequence
        (Ssequence
          (Sset _t'5
            (Efield
              (Ederef (Etempvar _c (tptr (Tstruct __191 noattr)))
                (Tstruct __191 noattr)) _pos tuint))
          (Sifthenelse (Ebinop Ogt (Etempvar _t'5 tuint)
                         (Econst_int (Int.repr 112) tuint) tint)
            (Ssequence
              (Ssequence
                (Sset _t'6
                  (Efield
                    (Ederef (Etempvar _c (tptr (Tstruct __191 noattr)))
                      (Tstruct __191 noattr)) _pos tuint))
                (Ssequence
                  (Sset _t'7
                    (Efield
                      (Ederef (Etempvar _c (tptr (Tstruct __191 noattr)))
                        (Tstruct __191 noattr)) _pos tuint))
                  (Scall None
                    (Evar _memset (Tfunction
                                    ((tptr tvoid) :: tint :: tulong :: nil)
                                    (tptr tvoid) cc_default))
                    ((Ebinop Oadd
                       (Efield
                         (Ederef (Etempvar _c (tptr (Tstruct __191 noattr)))
                           (Tstruct __191 noattr)) _buf (tarray tuchar 128))
                       (Etempvar _t'6 tuint) (tptr tuchar)) ::
                     (Econst_int (Int.repr 0) tint) ::
                     (Ebinop Osub (Econst_int (Int.repr 128) tuint)
                       (Etempvar _t'7 tuint) tuint) :: nil))))
              (Ssequence
                (Scall None
                  (Evar _sha512_compress (Tfunction
                                           ((tptr tulong) :: (tptr tuchar) ::
                                            nil) tvoid cc_default))
                  ((Efield
                     (Ederef (Etempvar _c (tptr (Tstruct __191 noattr)))
                       (Tstruct __191 noattr)) _h (tarray tulong 8)) ::
                   (Efield
                     (Ederef (Etempvar _c (tptr (Tstruct __191 noattr)))
                       (Tstruct __191 noattr)) _buf (tarray tuchar 128)) ::
                   nil))
                (Sassign
                  (Efield
                    (Ederef (Etempvar _c (tptr (Tstruct __191 noattr)))
                      (Tstruct __191 noattr)) _pos tuint)
                  (Econst_int (Int.repr 0) tuint))))
            Sskip))
        (Ssequence
          (Ssequence
            (Sset _t'3
              (Efield
                (Ederef (Etempvar _c (tptr (Tstruct __191 noattr)))
                  (Tstruct __191 noattr)) _pos tuint))
            (Ssequence
              (Sset _t'4
                (Efield
                  (Ederef (Etempvar _c (tptr (Tstruct __191 noattr)))
                    (Tstruct __191 noattr)) _pos tuint))
              (Scall None
                (Evar _memset (Tfunction
                                ((tptr tvoid) :: tint :: tulong :: nil)
                                (tptr tvoid) cc_default))
                ((Ebinop Oadd
                   (Efield
                     (Ederef (Etempvar _c (tptr (Tstruct __191 noattr)))
                       (Tstruct __191 noattr)) _buf (tarray tuchar 128))
                   (Etempvar _t'3 tuint) (tptr tuchar)) ::
                 (Econst_int (Int.repr 0) tint) ::
                 (Ebinop Osub (Econst_int (Int.repr 112) tuint)
                   (Etempvar _t'4 tuint) tuint) :: nil))))
          (Ssequence
            (Scall None
              (Evar _wr_be64 (Tfunction ((tptr tuchar) :: tulong :: nil)
                               tvoid cc_default))
              ((Ebinop Oadd
                 (Efield
                   (Ederef (Etempvar _c (tptr (Tstruct __191 noattr)))
                     (Tstruct __191 noattr)) _buf (tarray tuchar 128))
                 (Econst_int (Int.repr 112) tuint) (tptr tuchar)) ::
               (Etempvar _hi tulong) :: nil))
            (Ssequence
              (Scall None
                (Evar _wr_be64 (Tfunction ((tptr tuchar) :: tulong :: nil)
                                 tvoid cc_default))
                ((Ebinop Oadd
                   (Efield
                     (Ederef (Etempvar _c (tptr (Tstruct __191 noattr)))
                       (Tstruct __191 noattr)) _buf (tarray tuchar 128))
                   (Econst_int (Int.repr 120) tuint) (tptr tuchar)) ::
                 (Etempvar _lo tulong) :: nil))
              (Ssequence
                (Scall None
                  (Evar _sha512_compress (Tfunction
                                           ((tptr tulong) :: (tptr tuchar) ::
                                            nil) tvoid cc_default))
                  ((Efield
                     (Ederef (Etempvar _c (tptr (Tstruct __191 noattr)))
                       (Tstruct __191 noattr)) _h (tarray tulong 8)) ::
                   (Efield
                     (Ederef (Etempvar _c (tptr (Tstruct __191 noattr)))
                       (Tstruct __191 noattr)) _buf (tarray tuchar 128)) ::
                   nil))
                (Ssequence
                  (Sset _i (Econst_int (Int.repr 0) tuint))
                  (Sloop
                    (Ssequence
                      (Sifthenelse (Ebinop Olt (Etempvar _i tuint)
                                     (Econst_int (Int.repr 8) tuint) tint)
                        Sskip
                        Sbreak)
                      (Ssequence
                        (Sset _t'2
                          (Ederef
                            (Ebinop Oadd
                              (Efield
                                (Ederef
                                  (Etempvar _c (tptr (Tstruct __191 noattr)))
                                  (Tstruct __191 noattr)) _h
                                (tarray tulong 8)) (Etempvar _i tuint)
                              (tptr tulong)) tulong))
                        (Scall None
                          (Evar _wr_be64 (Tfunction
                                           ((tptr tuchar) :: tulong :: nil)
                                           tvoid cc_default))
                          ((Ebinop Oadd (Etempvar _out (tptr tuchar))
                             (Ebinop Omul (Econst_int (Int.repr 8) tuint)
                               (Etempvar _i tuint) tuint) (tptr tuchar)) ::
                           (Etempvar _t'2 tulong) :: nil))))
                    (Sset _i
                      (Ebinop Oadd (Etempvar _i tuint)
                        (Econst_int (Int.repr 1) tint) tuint))))))))))))
|}.

Definition f_keccak_f1600 := {|
  fn_return := tvoid;
  fn_callconv := cc_default;
  fn_params := ((_s, (tptr tulong)) :: nil);
  fn_vars := ((_a, (tarray tulong 25)) :: (_c, (tarray tulong 5)) ::
              (_d, (tarray tulong 5)) :: nil);
  fn_temps := ((_lfsr, tuchar) :: (_rnd, tuint) :: (_cur, tulong) ::
               (_tmp, tulong) :: (_rc, tulong) :: (_x, tuint) ::
               (_y, tuint) :: (_t, tuint) :: (_r, tuint) :: (_j, tuint) ::
               (_nx, tuint) :: (_ny, tuint) :: (_b0, tulong) ::
               (_b1, tulong) :: (_b2, tulong) :: (_b3, tulong) ::
               (_b4, tulong) :: (_t'1, tuint) :: (_t'32, tulong) ::
               (_t'31, tulong) :: (_t'30, tulong) :: (_t'29, tulong) ::
               (_t'28, tulong) :: (_t'27, tulong) :: (_t'26, tulong) ::
               (_t'25, tulong) :: (_t'24, tulong) :: (_t'23, tulong) ::
               (_t'22, tulong) :: (_t'21, tulong) :: (_t'20, tulong) ::
               (_t'19, tulong) :: (_t'18, tulong) :: (_t'17, tulong) ::
               (_t'16, tulong) :: (_t'15, tulong) :: (_t'14, tulong) ::
               (_t'13, tulong) :: (_t'12, tulong) :: (_t'11, tulong) ::
               (_t'10, tulong) :: (_t'9, tulong) :: (_t'8, tulong) ::
               (_t'7, tulong) :: (_t'6, tulong) :: (_t'5, tulong) ::
               (_t'4, tulong) :: (_t'3, tulong) :: (_t'2, tulong) :: nil);
  fn_body :=
(Ssequence
  (Sset _lfsr (Ecast (Econst_int (Int.repr 1) tuint) tuchar))
  (Ssequence
    (Scall None
      (Evar _memcpy (Tfunction
                      ((tptr tvoid) :: (tptr tvoid) :: tulong :: nil)
                      (tptr tvoid) cc_default))
      ((Evar _a (tarray tulong 25)) :: (Etempvar _s (tptr tulong)) ::
       (Esizeof (tarray tulong 25) tulong) :: nil))
    (Ssequence
      (Ssequence
        (Sset _rnd (Econst_int (Int.repr 0) tuint))
        (Sloop
          (Ssequence
            (Sifthenelse (Ebinop Olt (Etempvar _rnd tuint)
                           (Econst_int (Int.repr 24) tuint) tint)
              Sskip
              Sbreak)
            (Ssequence
              (Sset _rc (Ecast (Econst_int (Int.repr 0) tuint) tulong))
              (Ssequence
                (Sset _r (Econst_int (Int.repr 0) tuint))
                (Ssequence
                  (Ssequence
                    (Sset _x (Econst_int (Int.repr 0) tuint))
                    (Sloop
                      (Ssequence
                        (Sifthenelse (Ebinop Olt (Etempvar _x tuint)
                                       (Econst_int (Int.repr 5) tuint) tint)
                          Sskip
                          Sbreak)
                        (Ssequence
                          (Sset _t'28
                            (Ederef
                              (Ebinop Oadd (Evar _a (tarray tulong 25))
                                (Etempvar _x tuint) (tptr tulong)) tulong))
                          (Ssequence
                            (Sset _t'29
                              (Ederef
                                (Ebinop Oadd (Evar _a (tarray tulong 25))
                                  (Ebinop Oadd (Etempvar _x tuint)
                                    (Econst_int (Int.repr 5) tuint) tuint)
                                  (tptr tulong)) tulong))
                            (Ssequence
                              (Sset _t'30
                                (Ederef
                                  (Ebinop Oadd (Evar _a (tarray tulong 25))
                                    (Ebinop Oadd (Etempvar _x tuint)
                                      (Econst_int (Int.repr 10) tuint) tuint)
                                    (tptr tulong)) tulong))
                              (Ssequence
                                (Sset _t'31
                                  (Ederef
                                    (Ebinop Oadd (Evar _a (tarray tulong 25))
                                      (Ebinop Oadd (Etempvar _x tuint)
                                        (Econst_int (Int.repr 15) tuint)
                                        tuint) (tptr tulong)) tulong))
                                (Ssequence
                                  (Sset _t'32
                                    (Ederef
                                      (Ebinop Oadd
                                        (Evar _a (tarray tulong 25))
                                        (Ebinop Oadd (Etempvar _x tuint)
                                          (Econst_int (Int.repr 20) tuint)
                                          tuint) (tptr tulong)) tulong))
                                  (Sassign
                                    (Ederef
                                      (Ebinop Oadd
                                        (Evar _c (tarray tulong 5))
                                        (Etempvar _x tuint) (tptr tulong))
                                      tulong)
                                    (Ebinop Oxor
                                      (Ebinop Oxor
                                        (Ebinop Oxor
                                          (Ebinop Oxor
                                            (Etempvar _t'28 tulong)
                                            (Etempvar _t'29 tulong) tulong)
                                          (Etempvar _t'30 tulong) tulong)
                                        (Etempvar _t'31 tulong) tulong)
                                      (Etempvar _t'32 tulong) tulong))))))))
                      (Sset _x
                        (Ebinop Oadd (Etempvar _x tuint)
                          (Econst_int (Int.repr 1) tint) tuint))))
                  (Ssequence
                    (Ssequence
                      (Sset _t'25
                        (Ederef
                          (Ebinop Oadd (Evar _c (tarray tulong 5))
                            (Econst_int (Int.repr 4) tint) (tptr tulong))
                          tulong))
                      (Ssequence
                        (Sset _t'26
                          (Ederef
                            (Ebinop Oadd (Evar _c (tarray tulong 5))
                              (Econst_int (Int.repr 1) tint) (tptr tulong))
                            tulong))
                        (Ssequence
                          (Sset _t'27
                            (Ederef
                              (Ebinop Oadd (Evar _c (tarray tulong 5))
                                (Econst_int (Int.repr 1) tint) (tptr tulong))
                              tulong))
                          (Sassign
                            (Ederef
                              (Ebinop Oadd (Evar _d (tarray tulong 5))
                                (Econst_int (Int.repr 0) tint) (tptr tulong))
                              tulong)
                            (Ebinop Oxor (Etempvar _t'25 tulong)
                              (Ebinop Oor
                                (Ebinop Oshl (Etempvar _t'26 tulong)
                                  (Econst_int (Int.repr 1) tuint) tulong)
                                (Ebinop Oshr (Etempvar _t'27 tulong)
                                  (Ebinop Osub
                                    (Econst_int (Int.repr 64) tuint)
                                    (Econst_int (Int.repr 1) tuint) tuint)
                                  tulong) tulong) tulong)))))
                    (Ssequence
                      (Ssequence
                        (Sset _t'22
                          (Ederef
                            (Ebinop Oadd (Evar _c (tarray tulong 5))
                              (Econst_int (Int.repr 0) tint) (tptr tulong))
                            tulong))
                        (Ssequence
                          (Sset _t'23
                            (Ederef
                              (Ebinop Oadd (Evar _c (tarray tulong 5))
                                (Econst_int (Int.repr 2) tint) (tptr tulong))
                              tulong))
                          (Ssequence
                            (Sset _t'24
                              (Ederef
                                (Ebinop Oadd (Evar _c (tarray tulong 5))
                                  (Econst_int (Int.repr 2) tint)
                                  (tptr tulong)) tulong))
                            (Sassign
                              (Ederef
                                (Ebinop Oadd (Evar _d (tarray tulong 5))
                                  (Econst_int (Int.repr 1) tint)
                                  (tptr tulong)) tulong)
                              (Ebinop Oxor (Etempvar _t'22 tulong)
                                (Ebinop Oor
                                  (Ebinop Oshl (Etempvar _t'23 tulong)
                                    (Econst_int (Int.repr 1) tuint) tulong)
                                  (Ebinop Oshr (Etempvar _t'24 tulong)
                                    (Ebinop Osub
                                      (Econst_int (Int.repr 64) tuint)
                                      (Econst_int (Int.repr 1) tuint) tuint)
                                    tulong) tulong) tulong)))))
                      (Ssequence
                        (Ssequence
                          (Sset _t'19
                            (Ederef
                              (Ebinop Oadd (Evar _c (tarray tulong 5))
                                (Econst_int (Int.repr 1) tint) (tptr tulong))
                              tulong))
                          (Ssequence
                            (Sset _t'20
                              (Ederef
                                (Ebinop Oadd (Evar _c (tarray tulong 5))
                                  (Econst_int (Int.repr 3) tint)
                                  (tptr tulong)) tulong))
                            (Ssequence
                              (Sset _t'21
                                (Ederef
                                  (Ebinop Oadd (Evar _c (tarray tulong 5))
                                    (Econst_int (Int.repr 3) tint)
                                    (tptr tulong)) tulong))
                              (Sassign
                                (Ederef
                                  (Ebinop Oadd (Evar _d (tarray tulong 5))
                                    (Econst_int (Int.repr 2) tint)
                                    (tptr tulong)) tulong)
                                (Ebinop Oxor (Etempvar _t'19 tulong)
                                  (Ebinop Oor
                                    (Ebinop Oshl (Etempvar _t'20 tulong)
                                      (Econst_int (Int.repr 1) tuint) tulong)
                                    (Ebinop Oshr (Etempvar _t'21 tulong)
                                      (Ebinop Osub
                                        (Econst_int (Int.repr 64) tuint)
                                        (Econst_int (Int.repr 1) tuint)
                                        tuint) tulong) tulong) tulong)))))
                        (Ssequence
                          (Ssequence
                            (Sset _t'16
                              (Ederef
                                (Ebinop Oadd (Evar _c (tarray tulong 5))
                                  (Econst_int (Int.repr 2) tint)
                                  (tptr tulong)) tulong))
                            (Ssequence
                              (Sset _t'17
                                (Ederef
                                  (Ebinop Oadd (Evar _c (tarray tulong 5))
                                    (Econst_int (Int.repr 4) tint)
                                    (tptr tulong)) tulong))
                              (Ssequence
                                (Sset _t'18
                                  (Ederef
                                    (Ebinop Oadd (Evar _c (tarray tulong 5))
                                      (Econst_int (Int.repr 4) tint)
                                      (tptr tulong)) tulong))
                                (Sassign
                                  (Ederef
                                    (Ebinop Oadd (Evar _d (tarray tulong 5))
                                      (Econst_int (Int.repr 3) tint)
                                      (tptr tulong)) tulong)
                                  (Ebinop Oxor (Etempvar _t'16 tulong)
                                    (Ebinop Oor
                                      (Ebinop Oshl (Etempvar _t'17 tulong)
                                        (Econst_int (Int.repr 1) tuint)
                                        tulong)
                                      (Ebinop Oshr (Etempvar _t'18 tulong)
                                        (Ebinop Osub
                                          (Econst_int (Int.repr 64) tuint)
                                          (Econst_int (Int.repr 1) tuint)
                                          tuint) tulong) tulong) tulong)))))
                          (Ssequence
                            (Ssequence
                              (Sset _t'13
                                (Ederef
                                  (Ebinop Oadd (Evar _c (tarray tulong 5))
                                    (Econst_int (Int.repr 3) tint)
                                    (tptr tulong)) tulong))
                              (Ssequence
                                (Sset _t'14
                                  (Ederef
                                    (Ebinop Oadd (Evar _c (tarray tulong 5))
                                      (Econst_int (Int.repr 0) tint)
                                      (tptr tulong)) tulong))
                                (Ssequence
                                  (Sset _t'15
                                    (Ederef
                                      (Ebinop Oadd
                                        (Evar _c (tarray tulong 5))
                                        (Econst_int (Int.repr 0) tint)
                                        (tptr tulong)) tulong))
                                  (Sassign
                                    (Ederef
                                      (Ebinop Oadd
                                        (Evar _d (tarray tulong 5))
                                        (Econst_int (Int.repr 4) tint)
                                        (tptr tulong)) tulong)
                                    (Ebinop Oxor (Etempvar _t'13 tulong)
                                      (Ebinop Oor
                                        (Ebinop Oshl (Etempvar _t'14 tulong)
                                          (Econst_int (Int.repr 1) tuint)
                                          tulong)
                                        (Ebinop Oshr (Etempvar _t'15 tulong)
                                          (Ebinop Osub
                                            (Econst_int (Int.repr 64) tuint)
                                            (Econst_int (Int.repr 1) tuint)
                                            tuint) tulong) tulong) tulong)))))
                            (Ssequence
                              (Ssequence
                                (Sset _y (Econst_int (Int.repr 0) tuint))
                                (Sloop
                                  (Ssequence
                                    (Sifthenelse (Ebinop Olt
                                                   (Etempvar _y tuint)
                                                   (Econst_int (Int.repr 25) tuint)
                                                   tint)
                                      Sskip
                                      Sbreak)
                                    (Ssequence
                                      (Ssequence
                                        (Sset _t'11
                                          (Ederef
                                            (Ebinop Oadd
                                              (Evar _a (tarray tulong 25))
                                              (Etempvar _y tuint)
                                              (tptr tulong)) tulong))
                                        (Ssequence
                                          (Sset _t'12
                                            (Ederef
                                              (Ebinop Oadd
                                                (Evar _d (tarray tulong 5))
                                                (Econst_int (Int.repr 0) tint)
                                                (tptr tulong)) tulong))
                                          (Sassign
                                            (Ederef
                                              (Ebinop Oadd
                                                (Evar _a (tarray tulong 25))
                                                (Etempvar _y tuint)
                                                (tptr tulong)) tulong)
                                            (Ebinop Oxor
                                              (Etempvar _t'11 tulong)
                                              (Etempvar _t'12 tulong) tulong))))
                                      (Ssequence
                                        (Ssequence
                                          (Sset _t'9
                                            (Ederef
                                              (Ebinop Oadd
                                                (Evar _a (tarray tulong 25))
                                                (Ebinop Oadd
                                                  (Etempvar _y tuint)
                                                  (Econst_int (Int.repr 1) tuint)
                                                  tuint) (tptr tulong))
                                              tulong))
                                          (Ssequence
                                            (Sset _t'10
                                              (Ederef
                                                (Ebinop Oadd
                                                  (Evar _d (tarray tulong 5))
                                                  (Econst_int (Int.repr 1) tint)
                                                  (tptr tulong)) tulong))
                                            (Sassign
                                              (Ederef
                                                (Ebinop Oadd
                                                  (Evar _a (tarray tulong 25))
                                                  (Ebinop Oadd
                                                    (Etempvar _y tuint)
                                                    (Econst_int (Int.repr 1) tuint)
                                                    tuint) (tptr tulong))
                                                tulong)
                                              (Ebinop Oxor
                                                (Etempvar _t'9 tulong)
                                                (Etempvar _t'10 tulong)
                                                tulong))))
                                        (Ssequence
                                          (Ssequence
                                            (Sset _t'7
                                              (Ederef
                                                (Ebinop Oadd
                                                  (Evar _a (tarray tulong 25))
                                                  (Ebinop Oadd
                                                    (Etempvar _y tuint)
                                                    (Econst_int (Int.repr 2) tuint)
                                                    tuint) (tptr tulong))
                                                tulong))
                                            (Ssequence
                                              (Sset _t'8
                                                (Ederef
                                                  (Ebinop Oadd
                                                    (Evar _d (tarray tulong 5))
                                                    (Econst_int (Int.repr 2) tint)
                                                    (tptr tulong)) tulong))
                                              (Sassign
                                                (Ederef
                                                  (Ebinop Oadd
                                                    (Evar _a (tarray tulong 25))
                                                    (Ebinop Oadd
                                                      (Etempvar _y tuint)
                                                      (Econst_int (Int.repr 2) tuint)
                                                      tuint) (tptr tulong))
                                                  tulong)
                                                (Ebinop Oxor
                                                  (Etempvar _t'7 tulong)
                                                  (Etempvar _t'8 tulong)
                                                  tulong))))
                                          (Ssequence
                                            (Ssequence
                                              (Sset _t'5
                                                (Ederef
                                                  (Ebinop Oadd
                                                    (Evar _a (tarray tulong 25))
                                                    (Ebinop Oadd
                                                      (Etempvar _y tuint)
                                                      (Econst_int (Int.repr 3) tuint)
                                                      tuint) (tptr tulong))
                                                  tulong))
                                              (Ssequence
                                                (Sset _t'6
                                                  (Ederef
                                                    (Ebinop Oadd
                                                      (Evar _d (tarray tulong 5))
                                                      (Econst_int (Int.repr 3) tint)
                                                      (tptr tulong)) tulong))
                                                (Sassign
                                                  (Ederef
                                                    (Ebinop Oadd
                                                      (Evar _a (tarray tulong 25))
                                                      (Ebinop Oadd
                                                        (Etempvar _y tuint)
                                                        (Econst_int (Int.repr 3) tuint)
                                                        tuint) (tptr tulong))
                                                    tulong)
                                                  (Ebinop Oxor
                                                    (Etempvar _t'5 tulong)
                                                    (Etempvar _t'6 tulong)
                                                    tulong))))
                                            (Ssequence
                                              (Sset _t'3
                                                (Ederef
                                                  (Ebinop Oadd
                                                    (Evar _a (tarray tulong 25))
                                                    (Ebinop Oadd
                                                      (Etempvar _y tuint)
                                                      (Econst_int (Int.repr 4) tuint)
                                                      tuint) (tptr tulong))
                                                  tulong))
                                              (Ssequence
                                                (Sset _t'4
                                                  (Ederef
                                                    (Ebinop Oadd
                                                      (Evar _d (tarray tulong 5))
                                                      (Econst_int (Int.repr 4) tint)
                                                      (tptr tulong)) tulong))
                                                (Sassign
                                                  (Ederef
                                                    (Ebinop Oadd
                                                      (Evar _a (tarray tulong 25))
                                                      (Ebinop Oadd
                                                        (Etempvar _y tuint)
                                                        (Econst_int (Int.repr 4) tuint)
                                                        tuint) (tptr tulong))
                                                    tulong)
                                                  (Ebinop Oxor
                                                    (Etempvar _t'3 tulong)
                                                    (Etempvar _t'4 tulong)
                                                    tulong)))))))))
                                  (Sset _y
                                    (Ebinop Oadd (Etempvar _y tuint)
                                      (Econst_int (Int.repr 5) tuint) tuint))))
                              (Ssequence
                                (Sset _x (Econst_int (Int.repr 1) tuint))
                                (Ssequence
                                  (Sset _y (Econst_int (Int.repr 0) tuint))
                                  (Ssequence
                                    (Sset _cur
                                      (Ederef
                                        (Ebinop Oadd
                                          (Evar _a (tarray tulong 25))
                                          (Econst_int (Int.repr 1) tint)
                                          (tptr tulong)) tulong))
                                    (Ssequence
                                      (Ssequence
                                        (Sset _t
                                          (Econst_int (Int.repr 1) tuint))
                                        (Sloop
                                          (Ssequence
                                            (Sifthenelse (Ebinop Ole
                                                           (Etempvar _t tuint)
                                                           (Econst_int (Int.repr 24) tuint)
                                                           tint)
                                              Sskip
                                              Sbreak)
                                            (Ssequence
                                              (Sset _nx (Etempvar _y tuint))
                                              (Ssequence
                                                (Sset _ny
                                                  (Ebinop Omod
                                                    (Ebinop Oadd
                                                      (Ebinop Omul
                                                        (Econst_int (Int.repr 2) tuint)
                                                        (Etempvar _x tuint)
                                                        tuint)
                                                      (Ebinop Omul
                                                        (Econst_int (Int.repr 3) tuint)
                                                        (Etempvar _y tuint)
                                                        tuint) tuint)
                                                    (Econst_int (Int.repr 5) tuint)
                                                    tuint))
                                                (Ssequence
                                                  (Sset _r
                                                    (Ebinop Oand
                                                      (Ebinop Oadd
                                                        (Etempvar _r tuint)
                                                        (Etempvar _t tuint)
                                                        tuint)
                                                      (Econst_int (Int.repr 63) tuint)
                                                      tuint))
                                                  (Ssequence
                                                    (Sset _tmp
                                                      (Ederef
                                                        (Ebinop Oadd
                                                          (Evar _a (tarray tulong 25))
                                                          (Ebinop Oadd
                                                            (Etempvar _nx tuint)
                                                            (Ebinop Omul
                                                              (Econst_int (Int.repr 5) tuint)
                                                              (Etempvar _ny tuint)
                                                              tuint) tuint)
                                                          (tptr tulong))
                                                        tulong))
                                                    (Ssequence
                                                      (Sassign
                                                        (Ederef
                                                          (Ebinop Oadd
                                                            (Evar _a (tarray tulong 25))
                                                            (Ebinop Oadd
                                                              (Etempvar _nx tuint)
                                                              (Ebinop Omul
                                                                (Econst_int (Int.repr 5) tuint)
                                                                (Etempvar _ny tuint)
                                                                tuint) tuint)
                                                            (tptr tulong))
                                                          tulong)
                                                        (Ebinop Oor
                                                          (Ebinop Oshl
                                                            (Etempvar _cur tulong)
                                                            (Etempvar _r tuint)
                                                            tulong)
                                                          (Ebinop Oshr
                                                            (Etempvar _cur tulong)
                                                            (Ebinop Osub
                                                              (Econst_int (Int.repr 64) tuint)
                                                              (Etempvar _r tuint)
                                                              tuint) tulong)
                                                          tulong))
                                                      (Ssequence
                                                        (Sset _cur
                                                          (Etempvar _tmp tulong))
                                                        (Ssequence
                                                          (Sset _x
                                                            (Etempvar _nx tuint))
                                                          (Sset _y
                                                            (Etempvar _ny tuint))))))))))
                                          (Sset _t
                                            (Ebinop Oadd (Etempvar _t tuint)
                                              (Econst_int (Int.repr 1) tint)
                                              tuint))))
                                      (Ssequence
                                        (Ssequence
                                          (Sset _y
                                            (Econst_int (Int.repr 0) tuint))
                                          (Sloop
                                            (Ssequence
                                              (Sifthenelse (Ebinop Olt
                                                             (Etempvar _y tuint)
                                                             (Econst_int (Int.repr 25) tuint)
                                                             tint)
                                                Sskip
                                                Sbreak)
                                              (Ssequence
                                                (Sset _b0
                                                  (Ederef
                                                    (Ebinop Oadd
                                                      (Evar _a (tarray tulong 25))
                                                      (Etempvar _y tuint)
                                                      (tptr tulong)) tulong))
                                                (Ssequence
                                                  (Sset _b1
                                                    (Ederef
                                                      (Ebinop Oadd
                                                        (Evar _a (tarray tulong 25))
                                                        (Ebinop Oadd
                                                          (Etempvar _y tuint)
                                                          (Econst_int (Int.repr 1) tuint)
                                                          tuint)
                                                        (tptr tulong))
                                                      tulong))
                                                  (Ssequence
                                                    (Sset _b2
                                                      (Ederef
                                                        (Ebinop Oadd
                                                          (Evar _a (tarray tulong 25))
                                                          (Ebinop Oadd
                                                            (Etempvar _y tuint)
                                                            (Econst_int (Int.repr 2) tuint)
                                                            tuint)
                                                          (tptr tulong))
                                                        tulong))
                                                    (Ssequence
                                                      (Sset _b3
                                                        (Ederef
                                                          (Ebinop Oadd
                                                            (Evar _a (tarray tulong 25))
                                                            (Ebinop Oadd
                                                              (Etempvar _y tuint)
                                                              (Econst_int (Int.repr 3) tuint)
                                                              tuint)
                                                            (tptr tulong))
                                                          tulong))
                                                      (Ssequence
                                                        (Sset _b4
                                                          (Ederef
                                                            (Ebinop Oadd
                                                              (Evar _a (tarray tulong 25))
                                                              (Ebinop Oadd
                                                                (Etempvar _y tuint)
                                                                (Econst_int (Int.repr 4) tuint)
                                                                tuint)
                                                              (tptr tulong))
                                                            tulong))
                                                        (Ssequence
                                                          (Sassign
                                                            (Ederef
                                                              (Ebinop Oadd
                                                                (Evar _a (tarray tulong 25))
                                                                (Etempvar _y tuint)
                                                                (tptr tulong))
                                                              tulong)
                                                            (Ebinop Oxor
                                                              (Etempvar _b0 tulong)
                                                              (Ebinop Oand
                                                                (Eunop Onotint
                                                                  (Etempvar _b1 tulong)
                                                                  tulong)
                                                                (Etempvar _b2 tulong)
                                                                tulong)
                                                              tulong))
                                                          (Ssequence
                                                            (Sassign
                                                              (Ederef
                                                                (Ebinop Oadd
                                                                  (Evar _a (tarray tulong 25))
                                                                  (Ebinop Oadd
                                                                    (Etempvar _y tuint)
                                                                    (Econst_int (Int.repr 1) tuint)
                                                                    tuint)
                                                                  (tptr tulong))
                                                                tulong)
                                                              (Ebinop Oxor
                                                                (Etempvar _b1 tulong)
                                                                (Ebinop Oand
                                                                  (Eunop Onotint
                                                                    (Etempvar _b2 tulong)
                                                                    tulong)
                                                                  (Etempvar _b3 tulong)
                                                                  tulong)
                                                                tulong))
                                                            (Ssequence
                                                              (Sassign
                                                                (Ederef
                                                                  (Ebinop Oadd
                                                                    (Evar _a (tarray tulong 25))
                                                                    (Ebinop Oadd
                                                                    (Etempvar _y tuint)
                                                                    (Econst_int (Int.repr 2) tuint)
                                                                    tuint)
                                                                    (tptr tulong))
                                                                  tulong)
                                                                (Ebinop Oxor
                                                                  (Etempvar _b2 tulong)
                                                                  (Ebinop Oand
                                                                    (Eunop Onotint
                                                                    (Etempvar _b3 tulong)
                                                                    tulong)
                                                                    (Etempvar _b4 tulong)
                                                                    tulong)
                                                                  tulong))
                                                              (Ssequence
                                                                (Sassign
                                                                  (Ederef
                                                                    (Ebinop Oadd
                                                                    (Evar _a (tarray tulong 25))
                                                                    (Ebinop Oadd
                                                                    (Etempvar _y tuint)
                                                                    (Econst_int (Int.repr 3) tuint)
                                                                    tuint)
                                                                    (tptr tulong))
                                                                    tulong)
                                                                  (Ebinop Oxor
                                                                    (Etempvar _b3 tulong)
                                                                    (Ebinop Oand
                                                                    (Eunop Onotint
                                                                    (Etempvar _b4 tulong)
                                                                    tulong)
                                                                    (Etempvar _b0 tulong)
                                                                    tulong)
                                                                    tulong))
                                                                (Sassign
                                                                  (Ederef
                                                                    (Ebinop Oadd
                                                                    (Evar _a (tarray tulong 25))
                                                                    (Ebinop Oadd
                                                                    (Etempvar _y tuint)
                                                                    (Econst_int (Int.repr 4) tuint)
                                                                    tuint)
                                                                    (tptr tulong))
                                                                    tulong)
                                                                  (Ebinop Oxor
                                                                    (Etempvar _b4 tulong)
                                                                    (Ebinop Oand
                                                                    (Eunop Onotint
                                                                    (Etempvar _b0 tulong)
                                                                    tulong)
                                                                    (Etempvar _b1 tulong)
                                                                    tulong)
                                                                    tulong))))))))))))
                                            (Sset _y
                                              (Ebinop Oadd
                                                (Etempvar _y tuint)
                                                (Econst_int (Int.repr 5) tuint)
                                                tuint))))
                                        (Ssequence
                                          (Ssequence
                                            (Sset _j
                                              (Econst_int (Int.repr 0) tuint))
                                            (Sloop
                                              (Ssequence
                                                (Sifthenelse (Ebinop Olt
                                                               (Etempvar _j tuint)
                                                               (Econst_int (Int.repr 7) tuint)
                                                               tint)
                                                  Sskip
                                                  Sbreak)
                                                (Ssequence
                                                  (Sifthenelse (Ebinop Oand
                                                                 (Etempvar _lfsr tuchar)
                                                                 (Econst_int (Int.repr 1) tuint)
                                                                 tuint)
                                                    (Sset _rc
                                                      (Ebinop Oxor
                                                        (Etempvar _rc tulong)
                                                        (Ebinop Oshl
                                                          (Ecast
                                                            (Econst_int (Int.repr 1) tuint)
                                                            tulong)
                                                          (Ebinop Osub
                                                            (Ebinop Oshl
                                                              (Econst_int (Int.repr 1) tuint)
                                                              (Etempvar _j tuint)
                                                              tuint)
                                                            (Econst_int (Int.repr 1) tuint)
                                                            tuint) tulong)
                                                        tulong))
                                                    Sskip)
                                                  (Ssequence
                                                    (Sifthenelse (Ebinop Oand
                                                                   (Etempvar _lfsr tuchar)
                                                                   (Econst_int (Int.repr 128) tuint)
                                                                   tuint)
                                                      (Sset _t'1
                                                        (Ecast
                                                          (Econst_int (Int.repr 113) tuint)
                                                          tuint))
                                                      (Sset _t'1
                                                        (Ecast
                                                          (Econst_int (Int.repr 0) tuint)
                                                          tuint)))
                                                    (Sset _lfsr
                                                      (Ecast
                                                        (Ecast
                                                          (Ebinop Oxor
                                                            (Ebinop Oshl
                                                              (Etempvar _lfsr tuchar)
                                                              (Econst_int (Int.repr 1) tuint)
                                                              tint)
                                                            (Etempvar _t'1 tuint)
                                                            tuint) tuchar)
                                                        tuchar)))))
                                              (Sset _j
                                                (Ebinop Oadd
                                                  (Etempvar _j tuint)
                                                  (Econst_int (Int.repr 1) tint)
                                                  tuint))))
                                          (Ssequence
                                            (Sset _t'2
                                              (Ederef
                                                (Ebinop Oadd
                                                  (Evar _a (tarray tulong 25))
                                                  (Econst_int (Int.repr 0) tint)
                                                  (tptr tulong)) tulong))
                                            (Sassign
                                              (Ederef
                                                (Ebinop Oadd
                                                  (Evar _a (tarray tulong 25))
                                                  (Econst_int (Int.repr 0) tint)
                                                  (tptr tulong)) tulong)
                                              (Ebinop Oxor
                                                (Etempvar _t'2 tulong)
                                                (Etempvar _rc tulong) tulong)))))))))))))))))))
          (Sset _rnd
            (Ebinop Oadd (Etempvar _rnd tuint) (Econst_int (Int.repr 1) tint)
              tuint))))
      (Scall None
        (Evar _memcpy (Tfunction
                        ((tptr tvoid) :: (tptr tvoid) :: tulong :: nil)
                        (tptr tvoid) cc_default))
        ((Etempvar _s (tptr tulong)) :: (Evar _a (tarray tulong 25)) ::
         (Esizeof (tarray tulong 25) tulong) :: nil)))))
|}.

Definition f_sha3_512_init := {|
  fn_return := tvoid;
  fn_callconv := cc_default;
  fn_params := ((_c, (tptr (Tstruct __193 noattr))) :: nil);
  fn_vars := nil;
  fn_temps := nil;
  fn_body :=
(Ssequence
  (Scall None
    (Evar _memset (Tfunction ((tptr tvoid) :: tint :: tulong :: nil)
                    (tptr tvoid) cc_default))
    ((Efield
       (Ederef (Etempvar _c (tptr (Tstruct __193 noattr)))
         (Tstruct __193 noattr)) _s (tarray tulong 25)) ::
     (Econst_int (Int.repr 0) tint) :: (Esizeof (tarray tulong 25) tulong) ::
     nil))
  (Sassign
    (Efield
      (Ederef (Etempvar _c (tptr (Tstruct __193 noattr)))
        (Tstruct __193 noattr)) _pos tuint) (Econst_int (Int.repr 0) tuint)))
|}.

Definition f_sha3_512_update := {|
  fn_return := tvoid;
  fn_callconv := cc_default;
  fn_params := ((_c, (tptr (Tstruct __193 noattr))) :: (_p, (tptr tuchar)) ::
                (_n, tuint) :: nil);
  fn_vars := nil;
  fn_temps := ((_off, tuint) :: (_k, tuint) :: (_t'5, tuint) ::
               (_t'4, tulong) :: (_t'3, tuint) :: (_t'2, tuint) ::
               (_t'1, tint) :: (_t'19, tuint) :: (_t'18, tuint) ::
               (_t'17, tuchar) :: (_t'16, tulong) :: (_t'15, tuint) ::
               (_t'14, tuint) :: (_t'13, tuint) :: (_t'12, tulong) ::
               (_t'11, tuint) :: (_t'10, tuchar) :: (_t'9, tulong) ::
               (_t'8, tuint) :: (_t'7, tuint) :: (_t'6, tuint) :: nil);
  fn_body :=
(Ssequence
  (Sset _off (Econst_int (Int.repr 0) tuint))
  (Ssequence
    (Sloop
      (Ssequence
        (Ssequence
          (Sifthenelse (Ebinop Olt (Etempvar _off tuint) (Etempvar _n tuint)
                         tint)
            (Ssequence
              (Sset _t'19
                (Efield
                  (Ederef (Etempvar _c (tptr (Tstruct __193 noattr)))
                    (Tstruct __193 noattr)) _pos tuint))
              (Sset _t'1
                (Ecast
                  (Ebinop Ogt (Etempvar _t'19 tuint)
                    (Econst_int (Int.repr 0) tuint) tint) tbool)))
            (Sset _t'1 (Econst_int (Int.repr 0) tint)))
          (Sifthenelse (Etempvar _t'1 tint) Sskip Sbreak))
        (Ssequence
          (Ssequence
            (Ssequence
              (Sset _t'2 (Etempvar _off tuint))
              (Sset _off
                (Ebinop Oadd (Etempvar _t'2 tuint)
                  (Econst_int (Int.repr 1) tint) tuint)))
            (Ssequence
              (Sset _t'14
                (Efield
                  (Ederef (Etempvar _c (tptr (Tstruct __193 noattr)))
                    (Tstruct __193 noattr)) _pos tuint))
              (Ssequence
                (Sset _t'15
                  (Efield
                    (Ederef (Etempvar _c (tptr (Tstruct __193 noattr)))
                      (Tstruct __193 noattr)) _pos tuint))
                (Ssequence
                  (Sset _t'16
                    (Ederef
                      (Ebinop Oadd
                        (Efield
                          (Ederef (Etempvar _c (tptr (Tstruct __193 noattr)))
                            (Tstruct __193 noattr)) _s (tarray tulong 25))
                        (Ebinop Oshr (Etempvar _t'15 tuint)
                          (Econst_int (Int.repr 3) tuint) tuint)
                        (tptr tulong)) tulong))
                  (Ssequence
                    (Sset _t'17
                      (Ederef
                        (Ebinop Oadd (Etempvar _p (tptr tuchar))
                          (Etempvar _t'2 tuint) (tptr tuchar)) tuchar))
                    (Ssequence
                      (Sset _t'18
                        (Efield
                          (Ederef (Etempvar _c (tptr (Tstruct __193 noattr)))
                            (Tstruct __193 noattr)) _pos tuint))
                      (Sassign
                        (Ederef
                          (Ebinop Oadd
                            (Efield
                              (Ederef
                                (Etempvar _c (tptr (Tstruct __193 noattr)))
                                (Tstruct __193 noattr)) _s
                              (tarray tulong 25))
                            (Ebinop Oshr (Etempvar _t'14 tuint)
                              (Econst_int (Int.repr 3) tuint) tuint)
                            (tptr tulong)) tulong)
                        (Ebinop Oxor (Etempvar _t'16 tulong)
                          (Ebinop Oshl (Ecast (Etempvar _t'17 tuchar) tulong)
                            (Ebinop Omul
                              (Ebinop Oand (Etempvar _t'18 tuint)
                                (Econst_int (Int.repr 7) tuint) tuint)
                              (Econst_int (Int.repr 8) tuint) tuint) tulong)
                          tulong))))))))
          (Ssequence
            (Ssequence
              (Ssequence
                (Sset _t'13
                  (Efield
                    (Ederef (Etempvar _c (tptr (Tstruct __193 noattr)))
                      (Tstruct __193 noattr)) _pos tuint))
                (Sset _t'3
                  (Ecast
                    (Ebinop Oadd (Etempvar _t'13 tuint)
                      (Econst_int (Int.repr 1) tint) tuint) tuint)))
              (Sassign
                (Efield
                  (Ederef (Etempvar _c (tptr (Tstruct __193 noattr)))
                    (Tstruct __193 noattr)) _pos tuint)
                (Etempvar _t'3 tuint)))
            (Sifthenelse (Ebinop Oeq (Etempvar _t'3 tuint)
                           (Econst_int (Int.repr 72) tuint) tint)
              (Ssequence
                (Scall None
                  (Evar _keccak_f1600 (Tfunction ((tptr tulong) :: nil) tvoid
                                        cc_default))
                  ((Efield
                     (Ederef (Etempvar _c (tptr (Tstruct __193 noattr)))
                       (Tstruct __193 noattr)) _s (tarray tulong 25)) :: nil))
                (Sassign
                  (Efield
                    (Ederef (Etempvar _c (tptr (Tstruct __193 noattr)))
                      (Tstruct __193 noattr)) _pos tuint)
                  (Econst_int (Int.repr 0) tuint)))
              Sskip))))
      Sskip)
    (Ssequence
      (Swhile
        (Ebinop Oge
          (Ebinop Osub (Etempvar _n tuint) (Etempvar _off tuint) tuint)
          (Econst_int (Int.repr 72) tuint) tint)
        (Ssequence
          (Ssequence
            (Sset _k (Econst_int (Int.repr 0) tuint))
            (Sloop
              (Ssequence
                (Sifthenelse (Ebinop Olt (Etempvar _k tuint)
                               (Econst_int (Int.repr 9) tuint) tint)
                  Sskip
                  Sbreak)
                (Ssequence
                  (Scall (Some _t'4)
                    (Evar _rd_le64_h (Tfunction ((tptr tuchar) :: nil) tulong
                                       cc_default))
                    ((Ebinop Oadd
                       (Ebinop Oadd (Etempvar _p (tptr tuchar))
                         (Etempvar _off tuint) (tptr tuchar))
                       (Ebinop Omul (Econst_int (Int.repr 8) tuint)
                         (Etempvar _k tuint) tuint) (tptr tuchar)) :: nil))
                  (Ssequence
                    (Sset _t'12
                      (Ederef
                        (Ebinop Oadd
                          (Efield
                            (Ederef
                              (Etempvar _c (tptr (Tstruct __193 noattr)))
                              (Tstruct __193 noattr)) _s (tarray tulong 25))
                          (Etempvar _k tuint) (tptr tulong)) tulong))
                    (Sassign
                      (Ederef
                        (Ebinop Oadd
                          (Efield
                            (Ederef
                              (Etempvar _c (tptr (Tstruct __193 noattr)))
                              (Tstruct __193 noattr)) _s (tarray tulong 25))
                          (Etempvar _k tuint) (tptr tulong)) tulong)
                      (Ebinop Oxor (Etempvar _t'12 tulong)
                        (Etempvar _t'4 tulong) tulong)))))
              (Sset _k
                (Ebinop Oadd (Etempvar _k tuint)
                  (Econst_int (Int.repr 1) tint) tuint))))
          (Ssequence
            (Scall None
              (Evar _keccak_f1600 (Tfunction ((tptr tulong) :: nil) tvoid
                                    cc_default))
              ((Efield
                 (Ederef (Etempvar _c (tptr (Tstruct __193 noattr)))
                   (Tstruct __193 noattr)) _s (tarray tulong 25)) :: nil))
            (Sset _off
              (Ebinop Oadd (Etempvar _off tuint)
                (Econst_int (Int.repr 72) tuint) tuint)))))
      (Swhile
        (Ebinop Olt (Etempvar _off tuint) (Etempvar _n tuint) tint)
        (Ssequence
          (Ssequence
            (Ssequence
              (Sset _t'5 (Etempvar _off tuint))
              (Sset _off
                (Ebinop Oadd (Etempvar _t'5 tuint)
                  (Econst_int (Int.repr 1) tint) tuint)))
            (Ssequence
              (Sset _t'7
                (Efield
                  (Ederef (Etempvar _c (tptr (Tstruct __193 noattr)))
                    (Tstruct __193 noattr)) _pos tuint))
              (Ssequence
                (Sset _t'8
                  (Efield
                    (Ederef (Etempvar _c (tptr (Tstruct __193 noattr)))
                      (Tstruct __193 noattr)) _pos tuint))
                (Ssequence
                  (Sset _t'9
                    (Ederef
                      (Ebinop Oadd
                        (Efield
                          (Ederef (Etempvar _c (tptr (Tstruct __193 noattr)))
                            (Tstruct __193 noattr)) _s (tarray tulong 25))
                        (Ebinop Oshr (Etempvar _t'8 tuint)
                          (Econst_int (Int.repr 3) tuint) tuint)
                        (tptr tulong)) tulong))
                  (Ssequence
                    (Sset _t'10
                      (Ederef
                        (Ebinop Oadd (Etempvar _p (tptr tuchar))
                          (Etempvar _t'5 tuint) (tptr tuchar)) tuchar))
                    (Ssequence
                      (Sset _t'11
                        (Efield
                          (Ederef (Etempvar _c (tptr (Tstruct __193 noattr)))
                            (Tstruct __193 noattr)) _pos tuint))
                      (Sassign
                        (Ederef
                          (Ebinop Oadd
                            (Efield
                              (Ederef
                                (Etempvar _c (tptr (Tstruct __193 noattr)))
                                (Tstruct __193 noattr)) _s
                              (tarray tulong 25))
                            (Ebinop Oshr (Etempvar _t'7 tuint)
                              (Econst_int (Int.repr 3) tuint) tuint)
                            (tptr tulong)) tulong)
                        (Ebinop Oxor (Etempvar _t'9 tulong)
                          (Ebinop Oshl (Ecast (Etempvar _t'10 tuchar) tulong)
                            (Ebinop Omul
                              (Ebinop Oand (Etempvar _t'11 tuint)
                                (Econst_int (Int.repr 7) tuint) tuint)
                              (Econst_int (Int.repr 8) tuint) tuint) tulong)
                          tulong))))))))
          (Ssequence
            (Sset _t'6
              (Efield
                (Ederef (Etempvar _c (tptr (Tstruct __193 noattr)))
                  (Tstruct __193 noattr)) _pos tuint))
            (Sassign
              (Efield
                (Ederef (Etempvar _c (tptr (Tstruct __193 noattr)))
                  (Tstruct __193 noattr)) _pos tuint)
              (Ebinop Oadd (Etempvar _t'6 tuint)
                (Econst_int (Int.repr 1) tint) tuint))))))))
|}.

Definition f_sha3_512_final := {|
  fn_return := tvoid;
  fn_callconv := cc_default;
  fn_params := ((_c, (tptr (Tstruct __193 noattr))) ::
                (_out, (tptr tuchar)) :: nil);
  fn_vars := nil;
  fn_temps := ((_i, tuint) :: (_t'6, tuint) :: (_t'5, tulong) ::
               (_t'4, tuint) :: (_t'3, tuint) :: (_t'2, tulong) ::
               (_t'1, tulong) :: nil);
  fn_body :=
(Ssequence
  (Ssequence
    (Sset _t'3
      (Efield
        (Ederef (Etempvar _c (tptr (Tstruct __193 noattr)))
          (Tstruct __193 noattr)) _pos tuint))
    (Ssequence
      (Sset _t'4
        (Efield
          (Ederef (Etempvar _c (tptr (Tstruct __193 noattr)))
            (Tstruct __193 noattr)) _pos tuint))
      (Ssequence
        (Sset _t'5
          (Ederef
            (Ebinop Oadd
              (Efield
                (Ederef (Etempvar _c (tptr (Tstruct __193 noattr)))
                  (Tstruct __193 noattr)) _s (tarray tulong 25))
              (Ebinop Oshr (Etempvar _t'4 tuint)
                (Econst_int (Int.repr 3) tuint) tuint) (tptr tulong)) tulong))
        (Ssequence
          (Sset _t'6
            (Efield
              (Ederef (Etempvar _c (tptr (Tstruct __193 noattr)))
                (Tstruct __193 noattr)) _pos tuint))
          (Sassign
            (Ederef
              (Ebinop Oadd
                (Efield
                  (Ederef (Etempvar _c (tptr (Tstruct __193 noattr)))
                    (Tstruct __193 noattr)) _s (tarray tulong 25))
                (Ebinop Oshr (Etempvar _t'3 tuint)
                  (Econst_int (Int.repr 3) tuint) tuint) (tptr tulong))
              tulong)
            (Ebinop Oxor (Etempvar _t'5 tulong)
              (Ebinop Oshl (Ecast (Econst_int (Int.repr 6) tuint) tulong)
                (Ebinop Omul
                  (Ebinop Oand (Etempvar _t'6 tuint)
                    (Econst_int (Int.repr 7) tuint) tuint)
                  (Econst_int (Int.repr 8) tuint) tuint) tulong) tulong))))))
  (Ssequence
    (Ssequence
      (Sset _t'2
        (Ederef
          (Ebinop Oadd
            (Efield
              (Ederef (Etempvar _c (tptr (Tstruct __193 noattr)))
                (Tstruct __193 noattr)) _s (tarray tulong 25))
            (Econst_int (Int.repr 8) tint) (tptr tulong)) tulong))
      (Sassign
        (Ederef
          (Ebinop Oadd
            (Efield
              (Ederef (Etempvar _c (tptr (Tstruct __193 noattr)))
                (Tstruct __193 noattr)) _s (tarray tulong 25))
            (Econst_int (Int.repr 8) tint) (tptr tulong)) tulong)
        (Ebinop Oxor (Etempvar _t'2 tulong)
          (Ebinop Oshl (Ecast (Econst_int (Int.repr 128) tuint) tulong)
            (Econst_int (Int.repr 56) tuint) tulong) tulong)))
    (Ssequence
      (Scall None
        (Evar _keccak_f1600 (Tfunction ((tptr tulong) :: nil) tvoid
                              cc_default))
        ((Efield
           (Ederef (Etempvar _c (tptr (Tstruct __193 noattr)))
             (Tstruct __193 noattr)) _s (tarray tulong 25)) :: nil))
      (Ssequence
        (Sset _i (Econst_int (Int.repr 0) tuint))
        (Sloop
          (Ssequence
            (Sifthenelse (Ebinop Olt (Etempvar _i tuint)
                           (Econst_int (Int.repr 64) tuint) tint)
              Sskip
              Sbreak)
            (Ssequence
              (Sset _t'1
                (Ederef
                  (Ebinop Oadd
                    (Efield
                      (Ederef (Etempvar _c (tptr (Tstruct __193 noattr)))
                        (Tstruct __193 noattr)) _s (tarray tulong 25))
                    (Ebinop Oshr (Etempvar _i tuint)
                      (Econst_int (Int.repr 3) tuint) tuint) (tptr tulong))
                  tulong))
              (Sassign
                (Ederef
                  (Ebinop Oadd (Etempvar _out (tptr tuchar))
                    (Etempvar _i tuint) (tptr tuchar)) tuchar)
                (Ecast
                  (Ebinop Oshr (Etempvar _t'1 tulong)
                    (Ebinop Omul
                      (Ebinop Oand (Etempvar _i tuint)
                        (Econst_int (Int.repr 7) tuint) tuint)
                      (Econst_int (Int.repr 8) tuint) tuint) tulong) tuchar))))
          (Sset _i
            (Ebinop Oadd (Etempvar _i tuint) (Econst_int (Int.repr 1) tint)
              tuint)))))))
|}.

Definition f_hv2_init := {|
  fn_return := tvoid;
  fn_callconv := cc_default;
  fn_params := ((_h, (tptr (Tstruct __195 noattr))) ::
                (_tag, (tptr tuchar)) :: (_tag_len, tuint) :: nil);
  fn_vars := nil;
  fn_temps := nil;
  fn_body :=
(Ssequence
  (Scall None
    (Evar _sha512_init (Tfunction ((tptr (Tstruct __191 noattr)) :: nil)
                         tvoid cc_default))
    ((Eaddrof
       (Efield
         (Ederef (Etempvar _h (tptr (Tstruct __195 noattr)))
           (Tstruct __195 noattr)) _s512 (Tstruct __191 noattr))
       (tptr (Tstruct __191 noattr))) :: nil))
  (Ssequence
    (Scall None
      (Evar _sha3_512_init (Tfunction ((tptr (Tstruct __193 noattr)) :: nil)
                             tvoid cc_default))
      ((Eaddrof
         (Efield
           (Ederef (Etempvar _h (tptr (Tstruct __195 noattr)))
             (Tstruct __195 noattr)) _s3 (Tstruct __193 noattr))
         (tptr (Tstruct __193 noattr))) :: nil))
    (Sifthenelse (Ebinop Ogt (Etempvar _tag_len tuint)
                   (Econst_int (Int.repr 0) tuint) tint)
      (Ssequence
        (Scall None
          (Evar _sha512_update (Tfunction
                                 ((tptr (Tstruct __191 noattr)) ::
                                  (tptr tuchar) :: tuint :: nil) tvoid
                                 cc_default))
          ((Eaddrof
             (Efield
               (Ederef (Etempvar _h (tptr (Tstruct __195 noattr)))
                 (Tstruct __195 noattr)) _s512 (Tstruct __191 noattr))
             (tptr (Tstruct __191 noattr))) ::
           (Etempvar _tag (tptr tuchar)) :: (Etempvar _tag_len tuint) :: nil))
        (Scall None
          (Evar _sha3_512_update (Tfunction
                                   ((tptr (Tstruct __193 noattr)) ::
                                    (tptr tuchar) :: tuint :: nil) tvoid
                                   cc_default))
          ((Eaddrof
             (Efield
               (Ederef (Etempvar _h (tptr (Tstruct __195 noattr)))
                 (Tstruct __195 noattr)) _s3 (Tstruct __193 noattr))
             (tptr (Tstruct __193 noattr))) ::
           (Etempvar _tag (tptr tuchar)) :: (Etempvar _tag_len tuint) :: nil)))
      Sskip)))
|}.

Definition f_hv2_update := {|
  fn_return := tvoid;
  fn_callconv := cc_default;
  fn_params := ((_h, (tptr (Tstruct __195 noattr))) :: (_p, (tptr tuchar)) ::
                (_n, tuint) :: nil);
  fn_vars := nil;
  fn_temps := nil;
  fn_body :=
(Sifthenelse (Ebinop Ogt (Etempvar _n tuint) (Econst_int (Int.repr 0) tuint)
               tint)
  (Ssequence
    (Scall None
      (Evar _sha512_update (Tfunction
                             ((tptr (Tstruct __191 noattr)) ::
                              (tptr tuchar) :: tuint :: nil) tvoid
                             cc_default))
      ((Eaddrof
         (Efield
           (Ederef (Etempvar _h (tptr (Tstruct __195 noattr)))
             (Tstruct __195 noattr)) _s512 (Tstruct __191 noattr))
         (tptr (Tstruct __191 noattr))) :: (Etempvar _p (tptr tuchar)) ::
       (Etempvar _n tuint) :: nil))
    (Scall None
      (Evar _sha3_512_update (Tfunction
                               ((tptr (Tstruct __193 noattr)) ::
                                (tptr tuchar) :: tuint :: nil) tvoid
                               cc_default))
      ((Eaddrof
         (Efield
           (Ederef (Etempvar _h (tptr (Tstruct __195 noattr)))
             (Tstruct __195 noattr)) _s3 (Tstruct __193 noattr))
         (tptr (Tstruct __193 noattr))) :: (Etempvar _p (tptr tuchar)) ::
       (Etempvar _n tuint) :: nil)))
  Sskip)
|}.

Definition f_hv2_final := {|
  fn_return := tvoid;
  fn_callconv := cc_default;
  fn_params := ((_h, (tptr (Tstruct __195 noattr))) ::
                (_out, (tptr tuchar)) :: nil);
  fn_vars := nil;
  fn_temps := nil;
  fn_body :=
(Ssequence
  (Scall None
    (Evar _sha512_final (Tfunction
                          ((tptr (Tstruct __191 noattr)) :: (tptr tuchar) ::
                           nil) tvoid cc_default))
    ((Eaddrof
       (Efield
         (Ederef (Etempvar _h (tptr (Tstruct __195 noattr)))
           (Tstruct __195 noattr)) _s512 (Tstruct __191 noattr))
       (tptr (Tstruct __191 noattr))) :: (Etempvar _out (tptr tuchar)) ::
     nil))
  (Scall None
    (Evar _sha3_512_final (Tfunction
                            ((tptr (Tstruct __193 noattr)) ::
                             (tptr tuchar) :: nil) tvoid cc_default))
    ((Eaddrof
       (Efield
         (Ederef (Etempvar _h (tptr (Tstruct __195 noattr)))
           (Tstruct __195 noattr)) _s3 (Tstruct __193 noattr))
       (tptr (Tstruct __193 noattr))) ::
     (Ebinop Oadd (Etempvar _out (tptr tuchar))
       (Econst_int (Int.repr 64) tuint) (tptr tuchar)) :: nil)))
|}.

Definition f_hv2_hash := {|
  fn_return := tvoid;
  fn_callconv := cc_default;
  fn_params := ((_tag, (tptr tuchar)) :: (_tag_len, tuint) ::
                (_p, (tptr tuchar)) :: (_n, tuint) ::
                (_out, (tptr tuchar)) :: nil);
  fn_vars := ((_h, (Tstruct __195 noattr)) :: nil);
  fn_temps := nil;
  fn_body :=
(Ssequence
  (Scall None
    (Evar _hv2_init (Tfunction
                      ((tptr (Tstruct __195 noattr)) :: (tptr tuchar) ::
                       tuint :: nil) tvoid cc_default))
    ((Eaddrof (Evar _h (Tstruct __195 noattr)) (tptr (Tstruct __195 noattr))) ::
     (Etempvar _tag (tptr tuchar)) :: (Etempvar _tag_len tuint) :: nil))
  (Ssequence
    (Scall None
      (Evar _hv2_update (Tfunction
                          ((tptr (Tstruct __195 noattr)) :: (tptr tuchar) ::
                           tuint :: nil) tvoid cc_default))
      ((Eaddrof (Evar _h (Tstruct __195 noattr))
         (tptr (Tstruct __195 noattr))) :: (Etempvar _p (tptr tuchar)) ::
       (Etempvar _n tuint) :: nil))
    (Scall None
      (Evar _hv2_final (Tfunction
                         ((tptr (Tstruct __195 noattr)) :: (tptr tuchar) ::
                          nil) tvoid cc_default))
      ((Eaddrof (Evar _h (Tstruct __195 noattr))
         (tptr (Tstruct __195 noattr))) :: (Etempvar _out (tptr tuchar)) ::
       nil))))
|}.

Definition composites : list composite_definition :=
(Composite __191 Struct
   (Member_plain _h (tarray tulong 8) ::
    Member_plain _buf (tarray tuchar 128) :: Member_plain _pos tuint ::
    Member_plain _nb tulong :: nil)
   noattr ::
 Composite __193 Struct
   (Member_plain _s (tarray tulong 25) :: Member_plain _pos tuint :: nil)
   noattr ::
 Composite __195 Struct
   (Member_plain _s512 (Tstruct __191 noattr) ::
    Member_plain _s3 (Tstruct __193 noattr) :: nil)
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
 (_memcpy,
   Gfun(External (EF_external "memcpy"
                   (mksignature (AST.Xptr :: AST.Xptr :: AST.Xlong :: nil)
                     AST.Xptr cc_default))
     ((tptr tvoid) :: (tptr tvoid) :: tulong :: nil) (tptr tvoid)
     cc_default)) ::
 (_memset,
   Gfun(External (EF_external "memset"
                   (mksignature (AST.Xptr :: AST.Xint :: AST.Xlong :: nil)
                     AST.Xptr cc_default))
     ((tptr tvoid) :: tint :: tulong :: nil) (tptr tvoid) cc_default)) ::
 (_rd_be64, Gfun(Internal f_rd_be64)) ::
 (_rd_le64_h, Gfun(Internal f_rd_le64_h)) ::
 (_wr_be64, Gfun(Internal f_wr_be64)) :: (_SHA512_H0, Gvar v_SHA512_H0) ::
 (_SHA512_K, Gvar v_SHA512_K) ::
 (_sha512_compress, Gfun(Internal f_sha512_compress)) ::
 (_sha512_init, Gfun(Internal f_sha512_init)) ::
 (_sha512_update, Gfun(Internal f_sha512_update)) ::
 (_sha512_final, Gfun(Internal f_sha512_final)) ::
 (_keccak_f1600, Gfun(Internal f_keccak_f1600)) ::
 (_sha3_512_init, Gfun(Internal f_sha3_512_init)) ::
 (_sha3_512_update, Gfun(Internal f_sha3_512_update)) ::
 (_sha3_512_final, Gfun(Internal f_sha3_512_final)) ::
 (_hv2_init, Gfun(Internal f_hv2_init)) ::
 (_hv2_update, Gfun(Internal f_hv2_update)) ::
 (_hv2_final, Gfun(Internal f_hv2_final)) ::
 (_hv2_hash, Gfun(Internal f_hv2_hash)) :: nil).

Definition public_idents : list ident :=
(_hv2_hash :: _hv2_final :: _hv2_update :: _hv2_init :: _sha3_512_final ::
 _sha3_512_update :: _sha3_512_init :: _sha512_final :: _sha512_update ::
 _sha512_init :: _memset :: _memcpy :: ___builtin_debug ::
 ___builtin_write32_reversed :: ___builtin_write16_reversed ::
 ___builtin_read32_reversed :: ___builtin_read16_reversed ::
 ___builtin_fnmsub :: ___builtin_fnmadd :: ___builtin_fmsub ::
 ___builtin_fmadd :: ___builtin_fmin :: ___builtin_fmax ::
 ___builtin_expect :: ___builtin_unreachable :: ___builtin_va_end ::
 ___builtin_va_copy :: ___builtin_va_arg :: ___builtin_va_start ::
 ___builtin_membar :: ___builtin_annot_intval :: ___builtin_annot ::
 ___builtin_sel :: ___builtin_memcpy_aligned :: ___builtin_sqrt ::
 ___builtin_fsqrt :: ___builtin_fabsf :: ___builtin_fabs ::
 ___builtin_ctzll :: ___builtin_ctzl :: ___builtin_ctz :: ___builtin_clzll ::
 ___builtin_clzl :: ___builtin_clz :: ___builtin_bswap16 ::
 ___builtin_bswap32 :: ___builtin_bswap :: ___builtin_bswap64 ::
 ___builtin_ais_annot :: ___compcert_i64_umulh :: ___compcert_i64_smulh ::
 ___compcert_i64_sar :: ___compcert_i64_shr :: ___compcert_i64_shl ::
 ___compcert_i64_umod :: ___compcert_i64_smod :: ___compcert_i64_udiv ::
 ___compcert_i64_sdiv :: ___compcert_i64_utof :: ___compcert_i64_stof ::
 ___compcert_i64_utod :: ___compcert_i64_stod :: ___compcert_i64_dtou ::
 ___compcert_i64_dtos :: ___compcert_va_composite ::
 ___compcert_va_float64 :: ___compcert_va_int64 :: ___compcert_va_int32 ::
 nil).

Definition prog : Clight.program := 
  mkprogram composites global_definitions public_idents _main Logic.I.


