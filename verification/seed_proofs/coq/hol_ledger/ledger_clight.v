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
  Definition source_file := "core/seed/ledger.c".
  Definition normalized := true.
End Info.

Definition __189 : ident := $"_189".
Definition __191 : ident := $"_191".
Definition __193 : ident := $"_193".
Definition __195 : ident := $"_195".
Definition __309 : ident := $"_309".
Definition __311 : ident := $"_311".
Definition __313 : ident := $"_313".
Definition __315 : ident := $"_315".
Definition __317 : ident := $"_317".
Definition __319 : ident := $"_319".
Definition __321 : ident := $"_321".
Definition __323 : ident := $"_323".
Definition __325 : ident := $"_325".
Definition __327 : ident := $"_327".
Definition __329 : ident := $"_329".
Definition __331 : ident := $"_331".
Definition __333 : ident := $"_333".
Definition __337 : ident := $"_337".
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
Definition ___stringlit_1 : ident := $"__stringlit_1".
Definition ___stringlit_2 : ident := $"__stringlit_2".
Definition ___stringlit_3 : ident := $"__stringlit_3".
Definition ___stringlit_4 : ident := $"__stringlit_4".
Definition ___stringlit_5 : ident := $"__stringlit_5".
Definition ___stringlit_6 : ident := $"__stringlit_6".
Definition ___stringlit_7 : ident := $"__stringlit_7".
Definition ___stringlit_8 : ident := $"__stringlit_8".
Definition ___stringlit_9 : ident := $"__stringlit_9".
Definition __rc : ident := $"_rc".
Definition __rc__1 : ident := $"_rc__1".
Definition __rc__10 : ident := $"_rc__10".
Definition __rc__11 : ident := $"_rc__11".
Definition __rc__12 : ident := $"_rc__12".
Definition __rc__2 : ident := $"_rc__2".
Definition __rc__3 : ident := $"_rc__3".
Definition __rc__4 : ident := $"_rc__4".
Definition __rc__5 : ident := $"_rc__5".
Definition __rc__6 : ident := $"_rc__6".
Definition __rc__7 : ident := $"_rc__7".
Definition __rc__8 : ident := $"_rc__8".
Definition __rc__9 : ident := $"_rc__9".
Definition _a : ident := $"a".
Definition _abs_idx : ident := $"abs_idx".
Definition _abs_rep_thm : ident := $"abs_rep_thm".
Definition _advance_tip : ident := $"advance_tip".
Definition _allow_ops : ident := $"allow_ops".
Definition _apply_kind : ident := $"apply_kind".
Definition _args : ident := $"args".
Definition _arity : ident := $"arity".
Definition _axioms : ident := $"axioms".
Definition _b : ident := $"b".
Definition _base : ident := $"base".
Definition _bh : ident := $"bh".
Definition _blob : ident := $"blob".
Definition _blob_tag : ident := $"blob_tag".
Definition _buf : ident := $"buf".
Definition _bvar_depth : ident := $"bvar_depth".
Definition _bw_l : ident := $"bw_l".
Definition _bw_memo : ident := $"bw_memo".
Definition _bw_n : ident := $"bw_n".
Definition _c : ident := $"c".
Definition _c_stk_ch : ident := $"c_stk_ch".
Definition _c_stk_id : ident := $"c_stk_id".
Definition _c_stk_k : ident := $"c_stk_k".
Definition _canon_emit : ident := $"canon_emit".
Definition _canon_term_hash : ident := $"canon_term_hash".
Definition _cap : ident := $"cap".
Definition _ce : ident := $"ce".
Definition _cert : ident := $"cert".
Definition _ch : ident := $"ch".
Definition _check_hdr : ident := $"check_hdr".
Definition _checkers : ident := $"checkers".
Definition _chk_code : ident := $"chk_code".
Definition _cidx : ident := $"cidx".
Definition _cl : ident := $"cl".
Definition _claim : ident := $"claim".
Definition _clen : ident := $"clen".
Definition _clen_out : ident := $"clen_out".
Definition _cnt : ident := $"cnt".
Definition _code : ident := $"code".
Definition _code_off : ident := $"code_off".
Definition _commit_tx : ident := $"commit_tx".
Definition _concl : ident := $"concl".
Definition _consts : ident := $"consts".
Definition _core_c_admit : ident := $"core_c_admit".
Definition _core_c_register_checker : ident := $"core_c_register_checker".
Definition _core_c_replay : ident := $"core_c_replay".
Definition _core_c_thm_canon : ident := $"core_c_thm_canon".
Definition _ctors : ident := $"ctors".
Definition _ctx : ident := $"ctx".
Definition _d : ident := $"d".
Definition _d_out : ident := $"d_out".
Definition _decode_records : ident := $"decode_records".
Definition _decode_tail : ident := $"decode_tail".
Definition _depth : ident := $"depth".
Definition _dg_keys : ident := $"dg_keys".
Definition _digest : ident := $"digest".
Definition _dst : ident := $"dst".
Definition _em : ident := $"em".
Definition _emit_b : ident := $"emit_b".
Definition _encode_pkg_mem : ident := $"encode_pkg_mem".
Definition _entered : ident := $"entered".
Definition _ep : ident := $"ep".
Definition _ext_id : ident := $"ext_id".
Definition _fuel : ident := $"fuel".
Definition _fuel_used : ident := $"fuel_used".
Definition _h : ident := $"h".
Definition _has_fvar : ident := $"has_fvar".
Definition _hash : ident := $"hash".
Definition _hit : ident := $"hit".
Definition _hol_admit_chk_body : ident := $"hol_admit_chk_body".
Definition _hol_collect_sig : ident := $"hol_collect_sig".
Definition _hol_exec_op : ident := $"hol_exec_op".
Definition _hol_find_const : ident := $"hol_find_const".
Definition _hol_find_ctor : ident := $"hol_find_ctor".
Definition _hol_find_thm : ident := $"hol_find_thm".
Definition _hol_insert_thm : ident := $"hol_insert_thm".
Definition _hol_mark : ident := $"hol_mark".
Definition _hol_mk_tm : ident := $"hol_mk_tm".
Definition _hol_mk_ty : ident := $"hol_mk_ty".
Definition _hol_reg_chk_body : ident := $"hol_reg_chk_body".
Definition _hol_rollback : ident := $"hol_rollback".
Definition _ht_ck_h : ident := $"ht_ck_h".
Definition _ht_ck_n : ident := $"ht_ck_n".
Definition _ht_cn_h : ident := $"ht_cn_h".
Definition _ht_cn_n : ident := $"ht_cn_n".
Definition _ht_ct_h : ident := $"ht_ct_h".
Definition _ht_ct_n : ident := $"ht_ct_n".
Definition _ht_th_h : ident := $"ht_th_h".
Definition _ht_th_n : ident := $"ht_th_n".
Definition _ht_tm_h : ident := $"ht_tm_h".
Definition _ht_tm_n : ident := $"ht_tm_n".
Definition _ht_ty_h : ident := $"ht_ty_h".
Definition _ht_ty_n : ident := $"ht_ty_n".
Definition _hv : ident := $"hv".
Definition _hv2_final : ident := $"hv2_final".
Definition _hv2_hash : ident := $"hv2_hash".
Definition _hv2_init : ident := $"hv2_init".
Definition _hv2_update : ident := $"hv2_update".
Definition _hyp_len : ident := $"hyp_len".
Definition _hyp_off : ident := $"hyp_off".
Definition _hyp_pool : ident := $"hyp_pool".
Definition _i : ident := $"i".
Definition _id : ident := $"id".
Definition _idx : ident := $"idx".
Definition _initialized : ident := $"initialized".
Definition _is_tm : ident := $"is_tm".
Definition _j : ident := $"j".
Definition _k : ident := $"k".
Definition _ka : ident := $"ka".
Definition _kb : ident := $"kb".
Definition _kind : ident := $"kind".
Definition _l : ident := $"l".
Definition _last : ident := $"last".
Definition _last_op : ident := $"last_op".
Definition _last_vm : ident := $"last_vm".
Definition _le_rd16 : ident := $"le_rd16".
Definition _le_rd32 : ident := $"le_rd32".
Definition _le_rd64 : ident := $"le_rd64".
Definition _le_wr16 : ident := $"le_wr16".
Definition _le_wr32 : ident := $"le_wr32".
Definition _le_wr64 : ident := $"le_wr64".
Definition _len : ident := $"len".
Definition _lvl : ident := $"lvl".
Definition _m : ident := $"m".
Definition _main : ident := $"main".
Definition _max_tyvar : ident := $"max_tyvar".
Definition _mem_hi : ident := $"mem_hi".
Definition _mem_wr : ident := $"mem_wr".
Definition _memcmp : ident := $"memcmp".
Definition _memcpy : ident := $"memcpy".
Definition _mk : ident := $"mk".
Definition _n : ident := $"n".
Definition _n_checkers : ident := $"n_checkers".
Definition _n_chk_code : ident := $"n_chk_code".
Definition _n_cn : ident := $"n_cn".
Definition _n_consts : ident := $"n_consts".
Definition _n_ct : ident := $"n_ct".
Definition _n_ctors : ident := $"n_ctors".
Definition _n_ctx : ident := $"n_ctx".
Definition _n_entries : ident := $"n_entries".
Definition _n_hyps : ident := $"n_hyps".
Definition _n_instrs : ident := $"n_instrs".
Definition _n_pool_tm : ident := $"n_pool_tm".
Definition _n_pool_ty : ident := $"n_pool_ty".
Definition _n_rec : ident := $"n_rec".
Definition _n_steps : ident := $"n_steps".
Definition _n_terms : ident := $"n_terms".
Definition _n_thms : ident := $"n_thms".
Definition _n_ty_args : ident := $"n_ty_args".
Definition _n_types : ident := $"n_types".
Definition _nb : ident := $"nb".
Definition _nd : ident := $"nd".
Definition _nd__1 : ident := $"nd__1".
Definition _ni : ident := $"ni".
Definition _nu : ident := $"nu".
Definition _o : ident := $"o".
Definition _off : ident := $"off".
Definition _out : ident := $"out".
Definition _owner : ident := $"owner".
Definition _p : ident := $"p".
Definition _pad : ident := $"pad".
Definition _pc : ident := $"pc".
Definition _pool_tm : ident := $"pool_tm".
Definition _pool_ty : ident := $"pool_ty".
Definition _pos : ident := $"pos".
Definition _prog_lvl : ident := $"prog_lvl".
Definition _r : ident := $"r".
Definition _rc : ident := $"rc".
Definition _rd_u16 : ident := $"rd_u16".
Definition _rd_u32 : ident := $"rd_u32".
Definition _rd_u64 : ident := $"rd_u64".
Definition _rd_u8 : ident := $"rd_u8".
Definition _rec : ident := $"rec".
Definition _rec_out : ident := $"rec_out".
Definition _rep_abs_thm : ident := $"rep_abs_thm".
Definition _rep_idx : ident := $"rep_idx".
Definition _repl : ident := $"repl".
Definition _res : ident := $"res".
Definition _rhs : ident := $"rhs".
Definition _root : ident := $"root".
Definition _s : ident := $"s".
Definition _s3 : ident := $"s3".
Definition _s512 : ident := $"s512".
Definition _sig_cn : ident := $"sig_cn".
Definition _sig_ct : ident := $"sig_ct".
Definition _sound_thm : ident := $"sound_thm".
Definition _sp : ident := $"sp".
Definition _st : ident := $"st".
Definition _status : ident := $"status".
Definition _steps : ident := $"steps".
Definition _sthm : ident := $"sthm".
Definition _sub_ep_cur : ident := $"sub_ep_cur".
Definition _sub_ht : ident := $"sub_ht".
Definition _t : ident := $"t".
Definition _tag : ident := $"tag".
Definition _terms : ident := $"terms".
Definition _tgt : ident := $"tgt".
Definition _thms : ident := $"thms".
Definition _tip : ident := $"tip".
Definition _tl : ident := $"tl".
Definition _tlen : ident := $"tlen".
Definition _tm : ident := $"tm".
Definition _tm_memo : ident := $"tm_memo".
Definition _tm_stk : ident := $"tm_stk".
Definition _top : ident := $"top".
Definition _trap : ident := $"trap".
Definition _ty : ident := $"ty".
Definition _ty_args : ident := $"ty_args".
Definition _ty_bool : ident := $"ty_bool".
Definition _ty_ind : ident := $"ty_ind".
Definition _ty_memo : ident := $"ty_memo".
Definition _ty_stk : ident := $"ty_stk".
Definition _ty_val_stk : ident := $"ty_val_stk".
Definition _types : ident := $"types".
Definition _tyvar_ep : ident := $"tyvar_ep".
Definition _tyvar_ep_cur : ident := $"tyvar_ep_cur".
Definition _tyvar_val : ident := $"tyvar_val".
Definition _used_scratch : ident := $"used_scratch".
Definition _v : ident := $"v".
Definition _val : ident := $"val".
Definition _val_stk : ident := $"val_stk".
Definition _vis_cn : ident := $"vis_cn".
Definition _vis_ct : ident := $"vis_ct".
Definition _vis_ep : ident := $"vis_ep".
Definition _vis_tm : ident := $"vis_tm".
Definition _vis_ty : ident := $"vis_ty".
Definition _vm_mem : ident := $"vm_mem".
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
Definition _t'48 : ident := 175%positive.
Definition _t'49 : ident := 176%positive.
Definition _t'5 : ident := 132%positive.
Definition _t'50 : ident := 177%positive.
Definition _t'51 : ident := 178%positive.
Definition _t'52 : ident := 179%positive.
Definition _t'53 : ident := 180%positive.
Definition _t'54 : ident := 181%positive.
Definition _t'55 : ident := 182%positive.
Definition _t'56 : ident := 183%positive.
Definition _t'57 : ident := 184%positive.
Definition _t'58 : ident := 185%positive.
Definition _t'59 : ident := 186%positive.
Definition _t'6 : ident := 133%positive.
Definition _t'60 : ident := 187%positive.
Definition _t'61 : ident := 188%positive.
Definition _t'62 : ident := 189%positive.
Definition _t'63 : ident := 190%positive.
Definition _t'64 : ident := 191%positive.
Definition _t'65 : ident := 192%positive.
Definition _t'66 : ident := 193%positive.
Definition _t'67 : ident := 194%positive.
Definition _t'68 : ident := 195%positive.
Definition _t'69 : ident := 196%positive.
Definition _t'7 : ident := 134%positive.
Definition _t'70 : ident := 197%positive.
Definition _t'71 : ident := 198%positive.
Definition _t'72 : ident := 199%positive.
Definition _t'73 : ident := 200%positive.
Definition _t'74 : ident := 201%positive.
Definition _t'75 : ident := 202%positive.
Definition _t'76 : ident := 203%positive.
Definition _t'77 : ident := 204%positive.
Definition _t'78 : ident := 205%positive.
Definition _t'79 : ident := 206%positive.
Definition _t'8 : ident := 135%positive.
Definition _t'80 : ident := 207%positive.
Definition _t'81 : ident := 208%positive.
Definition _t'82 : ident := 209%positive.
Definition _t'83 : ident := 210%positive.
Definition _t'84 : ident := 211%positive.
Definition _t'85 : ident := 212%positive.
Definition _t'86 : ident := 213%positive.
Definition _t'87 : ident := 214%positive.
Definition _t'88 : ident := 215%positive.
Definition _t'89 : ident := 216%positive.
Definition _t'9 : ident := 136%positive.
Definition _t'90 : ident := 217%positive.
Definition _t'91 : ident := 218%positive.

Definition v___stringlit_4 := {|
  gvar_info := (tarray tschar 5);
  gvar_init := (Init_int8 (Int.repr 72) :: Init_int8 (Int.repr 79) ::
                Init_int8 (Int.repr 76) :: Init_int8 (Int.repr 66) ::
                Init_int8 (Int.repr 0) :: nil);
  gvar_readonly := true;
  gvar_volatile := false
|}.

Definition v___stringlit_8 := {|
  gvar_info := (tarray tschar 16);
  gvar_init := (Init_int8 (Int.repr 87) :: Init_int8 (Int.repr 82) ::
                Init_int8 (Int.repr 69) :: Init_int8 (Int.repr 76) ::
                Init_int8 (Int.repr 65) :: Init_int8 (Int.repr 45) ::
                Init_int8 (Int.repr 86) :: Init_int8 (Int.repr 50) ::
                Init_int8 (Int.repr 45) :: Init_int8 (Int.repr 76) ::
                Init_int8 (Int.repr 69) :: Init_int8 (Int.repr 68) ::
                Init_int8 (Int.repr 71) :: Init_int8 (Int.repr 69) ::
                Init_int8 (Int.repr 82) :: Init_int8 (Int.repr 0) :: nil);
  gvar_readonly := true;
  gvar_volatile := false
|}.

Definition v___stringlit_6 := {|
  gvar_info := (tarray tschar 13);
  gvar_init := (Init_int8 (Int.repr 87) :: Init_int8 (Int.repr 82) ::
                Init_int8 (Int.repr 69) :: Init_int8 (Int.repr 76) ::
                Init_int8 (Int.repr 65) :: Init_int8 (Int.repr 45) ::
                Init_int8 (Int.repr 86) :: Init_int8 (Int.repr 50) ::
                Init_int8 (Int.repr 45) :: Init_int8 (Int.repr 82) ::
                Init_int8 (Int.repr 69) :: Init_int8 (Int.repr 71) ::
                Init_int8 (Int.repr 0) :: nil);
  gvar_readonly := true;
  gvar_volatile := false
|}.

Definition v___stringlit_9 := {|
  gvar_info := (tarray tschar 5);
  gvar_init := (Init_int8 (Int.repr 76) :: Init_int8 (Int.repr 68) ::
                Init_int8 (Int.repr 71) :: Init_int8 (Int.repr 50) ::
                Init_int8 (Int.repr 0) :: nil);
  gvar_readonly := true;
  gvar_volatile := false
|}.

Definition v___stringlit_5 := {|
  gvar_info := (tarray tschar 13);
  gvar_init := (Init_int8 (Int.repr 87) :: Init_int8 (Int.repr 82) ::
                Init_int8 (Int.repr 69) :: Init_int8 (Int.repr 76) ::
                Init_int8 (Int.repr 65) :: Init_int8 (Int.repr 45) ::
                Init_int8 (Int.repr 86) :: Init_int8 (Int.repr 50) ::
                Init_int8 (Int.repr 45) :: Init_int8 (Int.repr 67) ::
                Init_int8 (Int.repr 72) :: Init_int8 (Int.repr 75) ::
                Init_int8 (Int.repr 0) :: nil);
  gvar_readonly := true;
  gvar_volatile := false
|}.

Definition v___stringlit_2 := {|
  gvar_info := (tarray tschar 5);
  gvar_init := (Init_int8 (Int.repr 67) :: Init_int8 (Int.repr 72) ::
                Init_int8 (Int.repr 75) :: Init_int8 (Int.repr 65) ::
                Init_int8 (Int.repr 0) :: nil);
  gvar_readonly := true;
  gvar_volatile := false
|}.

Definition v___stringlit_1 := {|
  gvar_info := (tarray tschar 13);
  gvar_init := (Init_int8 (Int.repr 87) :: Init_int8 (Int.repr 82) ::
                Init_int8 (Int.repr 69) :: Init_int8 (Int.repr 76) ::
                Init_int8 (Int.repr 65) :: Init_int8 (Int.repr 45) ::
                Init_int8 (Int.repr 86) :: Init_int8 (Int.repr 50) ::
                Init_int8 (Int.repr 45) :: Init_int8 (Int.repr 84) ::
                Init_int8 (Int.repr 72) :: Init_int8 (Int.repr 77) ::
                Init_int8 (Int.repr 0) :: nil);
  gvar_readonly := true;
  gvar_volatile := false
|}.

Definition v___stringlit_7 := {|
  gvar_info := (tarray tschar 14);
  gvar_init := (Init_int8 (Int.repr 87) :: Init_int8 (Int.repr 82) ::
                Init_int8 (Int.repr 69) :: Init_int8 (Int.repr 76) ::
                Init_int8 (Int.repr 65) :: Init_int8 (Int.repr 45) ::
                Init_int8 (Int.repr 86) :: Init_int8 (Int.repr 50) ::
                Init_int8 (Int.repr 45) :: Init_int8 (Int.repr 72) ::
                Init_int8 (Int.repr 79) :: Init_int8 (Int.repr 76) ::
                Init_int8 (Int.repr 66) :: Init_int8 (Int.repr 0) :: nil);
  gvar_readonly := true;
  gvar_volatile := false
|}.

Definition v___stringlit_3 := {|
  gvar_info := (tarray tschar 5);
  gvar_init := (Init_int8 (Int.repr 67) :: Init_int8 (Int.repr 72) ::
                Init_int8 (Int.repr 75) :: Init_int8 (Int.repr 82) ::
                Init_int8 (Int.repr 0) :: nil);
  gvar_readonly := true;
  gvar_volatile := false
|}.

Definition f_rd_u8 := {|
  fn_return := tint;
  fn_callconv := cc_default;
  fn_params := ((_b, (tptr tuchar)) :: (_l, tuint) :: (_p, (tptr tuint)) ::
                (_o, (tptr tuchar)) :: nil);
  fn_vars := nil;
  fn_temps := ((_t'1, tuint) :: (_t'3, tuint) :: (_t'2, tuchar) :: nil);
  fn_body :=
(Ssequence
  (Ssequence
    (Sset _t'3 (Ederef (Etempvar _p (tptr tuint)) tuint))
    (Sifthenelse (Ebinop Oge (Etempvar _t'3 tuint) (Etempvar _l tuint) tint)
      (Sreturn (Some (Econst_int (Int.repr (-1)) tint)))
      Sskip))
  (Ssequence
    (Ssequence
      (Ssequence
        (Sset _t'1 (Ederef (Etempvar _p (tptr tuint)) tuint))
        (Sassign (Ederef (Etempvar _p (tptr tuint)) tuint)
          (Ebinop Oadd (Etempvar _t'1 tuint) (Econst_int (Int.repr 1) tint)
            tuint)))
      (Ssequence
        (Sset _t'2
          (Ederef
            (Ebinop Oadd (Etempvar _b (tptr tuchar)) (Etempvar _t'1 tuint)
              (tptr tuchar)) tuchar))
        (Sassign (Ederef (Etempvar _o (tptr tuchar)) tuchar)
          (Etempvar _t'2 tuchar))))
    (Sreturn (Some (Econst_int (Int.repr 0) tint)))))
|}.

Definition f_rd_u16 := {|
  fn_return := tint;
  fn_callconv := cc_default;
  fn_params := ((_b, (tptr tuchar)) :: (_l, tuint) :: (_p, (tptr tuint)) ::
                (_o, (tptr tushort)) :: nil);
  fn_vars := nil;
  fn_temps := ((_t'1, tushort) :: (_t'4, tuint) :: (_t'3, tuint) ::
               (_t'2, tuint) :: nil);
  fn_body :=
(Ssequence
  (Ssequence
    (Sset _t'4 (Ederef (Etempvar _p (tptr tuint)) tuint))
    (Sifthenelse (Ebinop Olt
                   (Ebinop Osub (Etempvar _l tuint) (Etempvar _t'4 tuint)
                     tuint) (Econst_int (Int.repr 2) tuint) tint)
      (Sreturn (Some (Econst_int (Int.repr (-1)) tint)))
      Sskip))
  (Ssequence
    (Ssequence
      (Ssequence
        (Sset _t'3 (Ederef (Etempvar _p (tptr tuint)) tuint))
        (Scall (Some _t'1)
          (Evar _le_rd16 (Tfunction ((tptr tuchar) :: nil) tushort
                           cc_default))
          ((Ebinop Oadd (Etempvar _b (tptr tuchar)) (Etempvar _t'3 tuint)
             (tptr tuchar)) :: nil)))
      (Sassign (Ederef (Etempvar _o (tptr tushort)) tushort)
        (Etempvar _t'1 tushort)))
    (Ssequence
      (Ssequence
        (Sset _t'2 (Ederef (Etempvar _p (tptr tuint)) tuint))
        (Sassign (Ederef (Etempvar _p (tptr tuint)) tuint)
          (Ebinop Oadd (Etempvar _t'2 tuint) (Econst_int (Int.repr 2) tuint)
            tuint)))
      (Sreturn (Some (Econst_int (Int.repr 0) tint))))))
|}.

Definition f_rd_u32 := {|
  fn_return := tint;
  fn_callconv := cc_default;
  fn_params := ((_b, (tptr tuchar)) :: (_l, tuint) :: (_p, (tptr tuint)) ::
                (_o, (tptr tuint)) :: nil);
  fn_vars := nil;
  fn_temps := ((_t'1, tuint) :: (_t'4, tuint) :: (_t'3, tuint) ::
               (_t'2, tuint) :: nil);
  fn_body :=
(Ssequence
  (Ssequence
    (Sset _t'4 (Ederef (Etempvar _p (tptr tuint)) tuint))
    (Sifthenelse (Ebinop Olt
                   (Ebinop Osub (Etempvar _l tuint) (Etempvar _t'4 tuint)
                     tuint) (Econst_int (Int.repr 4) tuint) tint)
      (Sreturn (Some (Econst_int (Int.repr (-1)) tint)))
      Sskip))
  (Ssequence
    (Ssequence
      (Ssequence
        (Sset _t'3 (Ederef (Etempvar _p (tptr tuint)) tuint))
        (Scall (Some _t'1)
          (Evar _le_rd32 (Tfunction ((tptr tuchar) :: nil) tuint cc_default))
          ((Ebinop Oadd (Etempvar _b (tptr tuchar)) (Etempvar _t'3 tuint)
             (tptr tuchar)) :: nil)))
      (Sassign (Ederef (Etempvar _o (tptr tuint)) tuint)
        (Etempvar _t'1 tuint)))
    (Ssequence
      (Ssequence
        (Sset _t'2 (Ederef (Etempvar _p (tptr tuint)) tuint))
        (Sassign (Ederef (Etempvar _p (tptr tuint)) tuint)
          (Ebinop Oadd (Etempvar _t'2 tuint) (Econst_int (Int.repr 4) tuint)
            tuint)))
      (Sreturn (Some (Econst_int (Int.repr 0) tint))))))
|}.

Definition f_rd_u64 := {|
  fn_return := tint;
  fn_callconv := cc_default;
  fn_params := ((_b, (tptr tuchar)) :: (_l, tuint) :: (_p, (tptr tuint)) ::
                (_o, (tptr tulong)) :: nil);
  fn_vars := nil;
  fn_temps := ((_t'1, tulong) :: (_t'4, tuint) :: (_t'3, tuint) ::
               (_t'2, tuint) :: nil);
  fn_body :=
(Ssequence
  (Ssequence
    (Sset _t'4 (Ederef (Etempvar _p (tptr tuint)) tuint))
    (Sifthenelse (Ebinop Olt
                   (Ebinop Osub (Etempvar _l tuint) (Etempvar _t'4 tuint)
                     tuint) (Econst_int (Int.repr 8) tuint) tint)
      (Sreturn (Some (Econst_int (Int.repr (-1)) tint)))
      Sskip))
  (Ssequence
    (Ssequence
      (Ssequence
        (Sset _t'3 (Ederef (Etempvar _p (tptr tuint)) tuint))
        (Scall (Some _t'1)
          (Evar _le_rd64 (Tfunction ((tptr tuchar) :: nil) tulong cc_default))
          ((Ebinop Oadd (Etempvar _b (tptr tuchar)) (Etempvar _t'3 tuint)
             (tptr tuchar)) :: nil)))
      (Sassign (Ederef (Etempvar _o (tptr tulong)) tulong)
        (Etempvar _t'1 tulong)))
    (Ssequence
      (Ssequence
        (Sset _t'2 (Ederef (Etempvar _p (tptr tuint)) tuint))
        (Sassign (Ederef (Etempvar _p (tptr tuint)) tuint)
          (Ebinop Oadd (Etempvar _t'2 tuint) (Econst_int (Int.repr 8) tuint)
            tuint)))
      (Sreturn (Some (Econst_int (Int.repr 0) tint))))))
|}.

Definition f_emit_b := {|
  fn_return := tint;
  fn_callconv := cc_default;
  fn_params := ((_p, (tptr tuchar)) :: (_n, tuint) :: (_em, (tptr tuint)) ::
                (_hv, (tptr (Tstruct __195 noattr))) ::
                (_dst, (tptr tuchar)) :: (_cap, tuint) ::
                (_pos, (tptr tuint)) :: nil);
  fn_vars := nil;
  fn_temps := ((_t'5, tuint) :: (_t'4, tuint) :: (_t'3, tuint) ::
               (_t'2, tuint) :: (_t'1, tuint) :: nil);
  fn_body :=
(Ssequence
  (Ssequence
    (Sset _t'5 (Ederef (Etempvar _em (tptr tuint)) tuint))
    (Sifthenelse (Ebinop Ogt (Etempvar _n tuint)
                   (Ebinop Osub (Econst_int (Int.repr 4194304) tint)
                     (Etempvar _t'5 tuint) tuint) tint)
      (Sreturn (Some (Econst_int (Int.repr (-2)) tint)))
      Sskip))
  (Ssequence
    (Ssequence
      (Sset _t'4 (Ederef (Etempvar _em (tptr tuint)) tuint))
      (Sassign (Ederef (Etempvar _em (tptr tuint)) tuint)
        (Ebinop Oadd (Etempvar _t'4 tuint) (Etempvar _n tuint) tuint)))
    (Ssequence
      (Sifthenelse (Ebinop One (Etempvar _hv (tptr (Tstruct __195 noattr)))
                     (Ecast (Econst_int (Int.repr 0) tint) (tptr tvoid))
                     tint)
        (Scall None
          (Evar _hv2_update (Tfunction
                              ((tptr (Tstruct __195 noattr)) ::
                               (tptr tuchar) :: tuint :: nil) tvoid
                              cc_default))
          ((Etempvar _hv (tptr (Tstruct __195 noattr))) ::
           (Etempvar _p (tptr tuchar)) :: (Etempvar _n tuint) :: nil))
        Sskip)
      (Ssequence
        (Sifthenelse (Ebinop One (Etempvar _dst (tptr tuchar))
                       (Ecast (Econst_int (Int.repr 0) tint) (tptr tvoid))
                       tint)
          (Ssequence
            (Ssequence
              (Sset _t'3 (Ederef (Etempvar _pos (tptr tuint)) tuint))
              (Sifthenelse (Ebinop Ogt (Etempvar _n tuint)
                             (Ebinop Osub (Etempvar _cap tuint)
                               (Etempvar _t'3 tuint) tuint) tint)
                (Sreturn (Some (Econst_int (Int.repr (-2)) tint)))
                Sskip))
            (Ssequence
              (Ssequence
                (Sset _t'2 (Ederef (Etempvar _pos (tptr tuint)) tuint))
                (Scall None
                  (Evar _memcpy (Tfunction
                                  ((tptr tvoid) :: (tptr tvoid) :: tulong ::
                                   nil) (tptr tvoid) cc_default))
                  ((Ebinop Oadd (Etempvar _dst (tptr tuchar))
                     (Etempvar _t'2 tuint) (tptr tuchar)) ::
                   (Etempvar _p (tptr tuchar)) :: (Etempvar _n tuint) :: nil)))
              (Ssequence
                (Sset _t'1 (Ederef (Etempvar _pos (tptr tuint)) tuint))
                (Sassign (Ederef (Etempvar _pos (tptr tuint)) tuint)
                  (Ebinop Oadd (Etempvar _t'1 tuint) (Etempvar _n tuint)
                    tuint)))))
          Sskip)
        (Sreturn (Some (Econst_int (Int.repr 0) tint)))))))
|}.

Definition f_canon_emit := {|
  fn_return := tint;
  fn_callconv := cc_default;
  fn_params := ((_st, (tptr (Tstruct __337 noattr))) :: (_is_tm, tuint) ::
                (_root, tuint) :: (_hv, (tptr (Tstruct __195 noattr))) ::
                (_dst, (tptr tuchar)) :: (_cap, tuint) ::
                (_pos, (tptr tuint)) :: nil);
  fn_vars := ((_em, tuint) :: (_b, (tarray tuchar 8)) :: nil);
  fn_temps := ((_sp, tuint) :: (_top, tuint) :: (_k, tuint) ::
               (_id, tuint) :: (_ch, tuint) :: (_off, tuint) ::
               (_cnt, tuint) :: (_nd, (tptr (Tstruct __309 noattr))) ::
               (__rc, tint) :: (__rc__1, tint) ::
               (_nd__1, (tptr (Tstruct __311 noattr))) :: (__rc__2, tint) ::
               (__rc__3, tint) :: (__rc__4, tint) :: (_tgt, tuint) ::
               (_t'9, tuint) :: (_t'8, tint) :: (_t'7, tuint) ::
               (_t'6, tuint) :: (_t'5, tint) :: (_t'4, tint) ::
               (_t'3, tint) :: (_t'2, tint) :: (_t'1, tint) ::
               (_t'28, tuint) :: (_t'27, tuchar) :: (_t'26, tuint) ::
               (_t'25, tuint) :: (_t'24, tuint) :: (_t'23, tuchar) ::
               (_t'22, tuchar) :: (_t'21, tuchar) :: (_t'20, tuint) ::
               (_t'19, tuint) :: (_t'18, tuint) :: (_t'17, tuint) ::
               (_t'16, tuint) :: (_t'15, tuchar) :: (_t'14, tuchar) ::
               (_t'13, tuint) :: (_t'12, tuint) :: (_t'11, tuchar) ::
               (_t'10, tuint) :: nil);
  fn_body :=
(Ssequence
  (Sset _sp (Econst_int (Int.repr 1) tuint))
  (Ssequence
    (Sassign (Evar _em tuint) (Econst_int (Int.repr 0) tuint))
    (Ssequence
      (Sassign
        (Ederef
          (Ebinop Oadd
            (Efield
              (Ederef (Etempvar _st (tptr (Tstruct __337 noattr)))
                (Tstruct __337 noattr)) _c_stk_k (tarray tuint 1040))
            (Econst_int (Int.repr 0) tint) (tptr tuint)) tuint)
        (Etempvar _is_tm tuint))
      (Ssequence
        (Sassign
          (Ederef
            (Ebinop Oadd
              (Efield
                (Ederef (Etempvar _st (tptr (Tstruct __337 noattr)))
                  (Tstruct __337 noattr)) _c_stk_id (tarray tuint 1040))
              (Econst_int (Int.repr 0) tint) (tptr tuint)) tuint)
          (Etempvar _root tuint))
        (Ssequence
          (Sassign
            (Ederef
              (Ebinop Oadd
                (Efield
                  (Ederef (Etempvar _st (tptr (Tstruct __337 noattr)))
                    (Tstruct __337 noattr)) _c_stk_ch (tarray tuint 1040))
                (Econst_int (Int.repr 0) tint) (tptr tuint)) tuint)
            (Econst_int (Int.repr 0) tuint))
          (Ssequence
            (Swhile
              (Ebinop Ogt (Etempvar _sp tuint)
                (Econst_int (Int.repr 0) tuint) tint)
              (Ssequence
                (Sset _top
                  (Ebinop Osub (Etempvar _sp tuint)
                    (Econst_int (Int.repr 1) tuint) tuint))
                (Ssequence
                  (Sset _k
                    (Ederef
                      (Ebinop Oadd
                        (Efield
                          (Ederef
                            (Etempvar _st (tptr (Tstruct __337 noattr)))
                            (Tstruct __337 noattr)) _c_stk_k
                          (tarray tuint 1040)) (Etempvar _top tuint)
                        (tptr tuint)) tuint))
                  (Ssequence
                    (Sset _id
                      (Ederef
                        (Ebinop Oadd
                          (Efield
                            (Ederef
                              (Etempvar _st (tptr (Tstruct __337 noattr)))
                              (Tstruct __337 noattr)) _c_stk_id
                            (tarray tuint 1040)) (Etempvar _top tuint)
                          (tptr tuint)) tuint))
                    (Ssequence
                      (Sset _ch
                        (Ederef
                          (Ebinop Oadd
                            (Efield
                              (Ederef
                                (Etempvar _st (tptr (Tstruct __337 noattr)))
                                (Tstruct __337 noattr)) _c_stk_ch
                              (tarray tuint 1040)) (Etempvar _top tuint)
                            (tptr tuint)) tuint))
                      (Ssequence
                        (Sset _off (Econst_int (Int.repr 0) tuint))
                        (Ssequence
                          (Sset _cnt (Econst_int (Int.repr 0) tuint))
                          (Ssequence
                            (Sifthenelse (Ebinop Oeq (Etempvar _k tuint)
                                           (Econst_int (Int.repr 0) tuint)
                                           tint)
                              (Ssequence
                                (Sset _nd
                                  (Ebinop Oadd
                                    (Efield
                                      (Ederef
                                        (Etempvar _st (tptr (Tstruct __337 noattr)))
                                        (Tstruct __337 noattr)) _types
                                      (tarray (Tstruct __309 noattr) 1048576))
                                    (Etempvar _id tuint)
                                    (tptr (Tstruct __309 noattr))))
                                (Ssequence
                                  (Ssequence
                                    (Sset _t'27
                                      (Efield
                                        (Ederef
                                          (Etempvar _nd (tptr (Tstruct __309 noattr)))
                                          (Tstruct __309 noattr)) _tag
                                        tuchar))
                                    (Sifthenelse (Ebinop Oeq
                                                   (Etempvar _t'27 tuchar)
                                                   (Econst_int (Int.repr 0) tint)
                                                   tint)
                                      (Ssequence
                                        (Sassign
                                          (Ederef
                                            (Ebinop Oadd
                                              (Evar _b (tarray tuchar 8))
                                              (Econst_int (Int.repr 0) tint)
                                              (tptr tuchar)) tuchar)
                                          (Econst_int (Int.repr 0) tint))
                                        (Ssequence
                                          (Ssequence
                                            (Sset _t'28
                                              (Efield
                                                (Ederef
                                                  (Etempvar _nd (tptr (Tstruct __309 noattr)))
                                                  (Tstruct __309 noattr)) _a
                                                tuint))
                                            (Scall None
                                              (Evar _le_wr16 (Tfunction
                                                               ((tptr tuchar) ::
                                                                tushort ::
                                                                nil) tvoid
                                                               cc_default))
                                              ((Ebinop Oadd
                                                 (Evar _b (tarray tuchar 8))
                                                 (Econst_int (Int.repr 1) tuint)
                                                 (tptr tuchar)) ::
                                               (Ecast (Etempvar _t'28 tuint)
                                                 tushort) :: nil)))
                                          (Ssequence
                                            (Sloop
                                              (Ssequence
                                                (Ssequence
                                                  (Scall (Some _t'1)
                                                    (Evar _emit_b (Tfunction
                                                                    ((tptr tuchar) ::
                                                                    tuint ::
                                                                    (tptr tuint) ::
                                                                    (tptr (Tstruct __195 noattr)) ::
                                                                    (tptr tuchar) ::
                                                                    tuint ::
                                                                    (tptr tuint) ::
                                                                    nil) tint
                                                                    cc_default))
                                                    ((Evar _b (tarray tuchar 8)) ::
                                                     (Econst_int (Int.repr 3) tuint) ::
                                                     (Eaddrof
                                                       (Evar _em tuint)
                                                       (tptr tuint)) ::
                                                     (Etempvar _hv (tptr (Tstruct __195 noattr))) ::
                                                     (Etempvar _dst (tptr tuchar)) ::
                                                     (Etempvar _cap tuint) ::
                                                     (Etempvar _pos (tptr tuint)) ::
                                                     nil))
                                                  (Sset __rc
                                                    (Etempvar _t'1 tint)))
                                                (Sifthenelse (Ebinop One
                                                               (Etempvar __rc tint)
                                                               (Econst_int (Int.repr 0) tint)
                                                               tint)
                                                  (Sreturn (Some (Etempvar __rc tint)))
                                                  Sskip))
                                              Sbreak)
                                            (Ssequence
                                              (Sset _sp
                                                (Ebinop Osub
                                                  (Etempvar _sp tuint)
                                                  (Econst_int (Int.repr 1) tint)
                                                  tuint))
                                              Scontinue))))
                                      Sskip))
                                  (Ssequence
                                    (Sifthenelse (Ebinop Oeq
                                                   (Etempvar _ch tuint)
                                                   (Econst_int (Int.repr 0) tuint)
                                                   tint)
                                      (Ssequence
                                        (Sassign
                                          (Ederef
                                            (Ebinop Oadd
                                              (Evar _b (tarray tuchar 8))
                                              (Econst_int (Int.repr 0) tint)
                                              (tptr tuchar)) tuchar)
                                          (Econst_int (Int.repr 1) tint))
                                        (Ssequence
                                          (Ssequence
                                            (Sset _t'25
                                              (Efield
                                                (Ederef
                                                  (Etempvar _nd (tptr (Tstruct __309 noattr)))
                                                  (Tstruct __309 noattr)) _a
                                                tuint))
                                            (Ssequence
                                              (Sset _t'26
                                                (Efield
                                                  (Ederef
                                                    (Ebinop Oadd
                                                      (Efield
                                                        (Ederef
                                                          (Etempvar _st (tptr (Tstruct __337 noattr)))
                                                          (Tstruct __337 noattr))
                                                        _ctors
                                                        (tarray (Tstruct __313 noattr) 16384))
                                                      (Etempvar _t'25 tuint)
                                                      (tptr (Tstruct __313 noattr)))
                                                    (Tstruct __313 noattr))
                                                  _ext_id tuint))
                                              (Scall None
                                                (Evar _le_wr32 (Tfunction
                                                                 ((tptr tuchar) ::
                                                                  tuint ::
                                                                  nil) tvoid
                                                                 cc_default))
                                                ((Ebinop Oadd
                                                   (Evar _b (tarray tuchar 8))
                                                   (Econst_int (Int.repr 1) tuint)
                                                   (tptr tuchar)) ::
                                                 (Etempvar _t'26 tuint) ::
                                                 nil))))
                                          (Ssequence
                                            (Ssequence
                                              (Sset _t'24
                                                (Efield
                                                  (Ederef
                                                    (Etempvar _nd (tptr (Tstruct __309 noattr)))
                                                    (Tstruct __309 noattr))
                                                  _n tuint))
                                              (Scall None
                                                (Evar _le_wr16 (Tfunction
                                                                 ((tptr tuchar) ::
                                                                  tushort ::
                                                                  nil) tvoid
                                                                 cc_default))
                                                ((Ebinop Oadd
                                                   (Evar _b (tarray tuchar 8))
                                                   (Econst_int (Int.repr 5) tuint)
                                                   (tptr tuchar)) ::
                                                 (Ecast
                                                   (Etempvar _t'24 tuint)
                                                   tushort) :: nil)))
                                            (Sloop
                                              (Ssequence
                                                (Ssequence
                                                  (Scall (Some _t'2)
                                                    (Evar _emit_b (Tfunction
                                                                    ((tptr tuchar) ::
                                                                    tuint ::
                                                                    (tptr tuint) ::
                                                                    (tptr (Tstruct __195 noattr)) ::
                                                                    (tptr tuchar) ::
                                                                    tuint ::
                                                                    (tptr tuint) ::
                                                                    nil) tint
                                                                    cc_default))
                                                    ((Evar _b (tarray tuchar 8)) ::
                                                     (Econst_int (Int.repr 7) tuint) ::
                                                     (Eaddrof
                                                       (Evar _em tuint)
                                                       (tptr tuint)) ::
                                                     (Etempvar _hv (tptr (Tstruct __195 noattr))) ::
                                                     (Etempvar _dst (tptr tuchar)) ::
                                                     (Etempvar _cap tuint) ::
                                                     (Etempvar _pos (tptr tuint)) ::
                                                     nil))
                                                  (Sset __rc__1
                                                    (Etempvar _t'2 tint)))
                                                (Sifthenelse (Ebinop One
                                                               (Etempvar __rc__1 tint)
                                                               (Econst_int (Int.repr 0) tint)
                                                               tint)
                                                  (Sreturn (Some (Etempvar __rc__1 tint)))
                                                  Sskip))
                                              Sbreak))))
                                      Sskip)
                                    (Ssequence
                                      (Sset _off
                                        (Efield
                                          (Ederef
                                            (Etempvar _nd (tptr (Tstruct __309 noattr)))
                                            (Tstruct __309 noattr)) _off
                                          tuint))
                                      (Sset _cnt
                                        (Efield
                                          (Ederef
                                            (Etempvar _nd (tptr (Tstruct __309 noattr)))
                                            (Tstruct __309 noattr)) _n tuint))))))
                              (Ssequence
                                (Sset _nd__1
                                  (Ebinop Oadd
                                    (Efield
                                      (Ederef
                                        (Etempvar _st (tptr (Tstruct __337 noattr)))
                                        (Tstruct __337 noattr)) _terms
                                      (tarray (Tstruct __311 noattr) 4194304))
                                    (Etempvar _id tuint)
                                    (tptr (Tstruct __311 noattr))))
                                (Ssequence
                                  (Ssequence
                                    (Sset _t'22
                                      (Efield
                                        (Ederef
                                          (Etempvar _nd__1 (tptr (Tstruct __311 noattr)))
                                          (Tstruct __311 noattr)) _tag
                                        tuchar))
                                    (Sifthenelse (Ebinop Oeq
                                                   (Etempvar _t'22 tuchar)
                                                   (Econst_int (Int.repr 16) tint)
                                                   tint)
                                      (Sset _t'8
                                        (Econst_int (Int.repr 1) tint))
                                      (Ssequence
                                        (Sset _t'23
                                          (Efield
                                            (Ederef
                                              (Etempvar _nd__1 (tptr (Tstruct __311 noattr)))
                                              (Tstruct __311 noattr)) _tag
                                            tuchar))
                                        (Sset _t'8
                                          (Ecast
                                            (Ebinop Oeq
                                              (Etempvar _t'23 tuchar)
                                              (Econst_int (Int.repr 17) tint)
                                              tint) tbool)))))
                                  (Sifthenelse (Etempvar _t'8 tint)
                                    (Ssequence
                                      (Ssequence
                                        (Sset _t'21
                                          (Efield
                                            (Ederef
                                              (Etempvar _nd__1 (tptr (Tstruct __311 noattr)))
                                              (Tstruct __311 noattr)) _tag
                                            tuchar))
                                        (Sassign
                                          (Ederef
                                            (Ebinop Oadd
                                              (Evar _b (tarray tuchar 8))
                                              (Econst_int (Int.repr 0) tint)
                                              (tptr tuchar)) tuchar)
                                          (Etempvar _t'21 tuchar)))
                                      (Ssequence
                                        (Ssequence
                                          (Sset _t'20
                                            (Efield
                                              (Ederef
                                                (Etempvar _nd__1 (tptr (Tstruct __311 noattr)))
                                                (Tstruct __311 noattr)) _a
                                              tuint))
                                          (Scall None
                                            (Evar _le_wr32 (Tfunction
                                                             ((tptr tuchar) ::
                                                              tuint :: nil)
                                                             tvoid
                                                             cc_default))
                                            ((Ebinop Oadd
                                               (Evar _b (tarray tuchar 8))
                                               (Econst_int (Int.repr 1) tuint)
                                               (tptr tuchar)) ::
                                             (Etempvar _t'20 tuint) :: nil)))
                                        (Ssequence
                                          (Sloop
                                            (Ssequence
                                              (Ssequence
                                                (Scall (Some _t'3)
                                                  (Evar _emit_b (Tfunction
                                                                  ((tptr tuchar) ::
                                                                   tuint ::
                                                                   (tptr tuint) ::
                                                                   (tptr (Tstruct __195 noattr)) ::
                                                                   (tptr tuchar) ::
                                                                   tuint ::
                                                                   (tptr tuint) ::
                                                                   nil) tint
                                                                  cc_default))
                                                  ((Evar _b (tarray tuchar 8)) ::
                                                   (Econst_int (Int.repr 5) tuint) ::
                                                   (Eaddrof (Evar _em tuint)
                                                     (tptr tuint)) ::
                                                   (Etempvar _hv (tptr (Tstruct __195 noattr))) ::
                                                   (Etempvar _dst (tptr tuchar)) ::
                                                   (Etempvar _cap tuint) ::
                                                   (Etempvar _pos (tptr tuint)) ::
                                                   nil))
                                                (Sset __rc__2
                                                  (Etempvar _t'3 tint)))
                                              (Sifthenelse (Ebinop One
                                                             (Etempvar __rc__2 tint)
                                                             (Econst_int (Int.repr 0) tint)
                                                             tint)
                                                (Sreturn (Some (Etempvar __rc__2 tint)))
                                                Sskip))
                                            Sbreak)
                                          (Ssequence
                                            (Sassign
                                              (Ederef
                                                (Ebinop Oadd
                                                  (Efield
                                                    (Ederef
                                                      (Etempvar _st (tptr (Tstruct __337 noattr)))
                                                      (Tstruct __337 noattr))
                                                    _c_stk_k
                                                    (tarray tuint 1040))
                                                  (Etempvar _top tuint)
                                                  (tptr tuint)) tuint)
                                              (Econst_int (Int.repr 0) tuint))
                                            (Ssequence
                                              (Ssequence
                                                (Sset _t'19
                                                  (Efield
                                                    (Ederef
                                                      (Etempvar _nd__1 (tptr (Tstruct __311 noattr)))
                                                      (Tstruct __311 noattr))
                                                    _b tuint))
                                                (Sassign
                                                  (Ederef
                                                    (Ebinop Oadd
                                                      (Efield
                                                        (Ederef
                                                          (Etempvar _st (tptr (Tstruct __337 noattr)))
                                                          (Tstruct __337 noattr))
                                                        _c_stk_id
                                                        (tarray tuint 1040))
                                                      (Etempvar _top tuint)
                                                      (tptr tuint)) tuint)
                                                  (Etempvar _t'19 tuint)))
                                              (Ssequence
                                                (Sassign
                                                  (Ederef
                                                    (Ebinop Oadd
                                                      (Efield
                                                        (Ederef
                                                          (Etempvar _st (tptr (Tstruct __337 noattr)))
                                                          (Tstruct __337 noattr))
                                                        _c_stk_ch
                                                        (tarray tuint 1040))
                                                      (Etempvar _top tuint)
                                                      (tptr tuint)) tuint)
                                                  (Econst_int (Int.repr 0) tuint))
                                                Scontinue))))))
                                    (Ssequence
                                      (Sset _t'11
                                        (Efield
                                          (Ederef
                                            (Etempvar _nd__1 (tptr (Tstruct __311 noattr)))
                                            (Tstruct __311 noattr)) _tag
                                          tuchar))
                                      (Sifthenelse (Ebinop Oeq
                                                     (Etempvar _t'11 tuchar)
                                                     (Econst_int (Int.repr 18) tint)
                                                     tint)
                                        (Ssequence
                                          (Sifthenelse (Ebinop Oeq
                                                         (Etempvar _ch tuint)
                                                         (Econst_int (Int.repr 0) tuint)
                                                         tint)
                                            (Ssequence
                                              (Sassign
                                                (Ederef
                                                  (Ebinop Oadd
                                                    (Evar _b (tarray tuchar 8))
                                                    (Econst_int (Int.repr 0) tint)
                                                    (tptr tuchar)) tuchar)
                                                (Econst_int (Int.repr 18) tint))
                                              (Ssequence
                                                (Ssequence
                                                  (Sset _t'17
                                                    (Efield
                                                      (Ederef
                                                        (Etempvar _nd__1 (tptr (Tstruct __311 noattr)))
                                                        (Tstruct __311 noattr))
                                                      _a tuint))
                                                  (Ssequence
                                                    (Sset _t'18
                                                      (Efield
                                                        (Ederef
                                                          (Ebinop Oadd
                                                            (Efield
                                                              (Ederef
                                                                (Etempvar _st (tptr (Tstruct __337 noattr)))
                                                                (Tstruct __337 noattr))
                                                              _consts
                                                              (tarray (Tstruct __315 noattr) 131072))
                                                            (Etempvar _t'17 tuint)
                                                            (tptr (Tstruct __315 noattr)))
                                                          (Tstruct __315 noattr))
                                                        _ext_id tuint))
                                                    (Scall None
                                                      (Evar _le_wr32 
                                                      (Tfunction
                                                        ((tptr tuchar) ::
                                                         tuint :: nil) tvoid
                                                        cc_default))
                                                      ((Ebinop Oadd
                                                         (Evar _b (tarray tuchar 8))
                                                         (Econst_int (Int.repr 1) tuint)
                                                         (tptr tuchar)) ::
                                                       (Etempvar _t'18 tuint) ::
                                                       nil))))
                                                (Ssequence
                                                  (Ssequence
                                                    (Sset _t'16
                                                      (Efield
                                                        (Ederef
                                                          (Etempvar _nd__1 (tptr (Tstruct __311 noattr)))
                                                          (Tstruct __311 noattr))
                                                        _n tuint))
                                                    (Scall None
                                                      (Evar _le_wr16 
                                                      (Tfunction
                                                        ((tptr tuchar) ::
                                                         tushort :: nil)
                                                        tvoid cc_default))
                                                      ((Ebinop Oadd
                                                         (Evar _b (tarray tuchar 8))
                                                         (Econst_int (Int.repr 5) tuint)
                                                         (tptr tuchar)) ::
                                                       (Ecast
                                                         (Etempvar _t'16 tuint)
                                                         tushort) :: nil)))
                                                  (Sloop
                                                    (Ssequence
                                                      (Ssequence
                                                        (Scall (Some _t'4)
                                                          (Evar _emit_b 
                                                          (Tfunction
                                                            ((tptr tuchar) ::
                                                             tuint ::
                                                             (tptr tuint) ::
                                                             (tptr (Tstruct __195 noattr)) ::
                                                             (tptr tuchar) ::
                                                             tuint ::
                                                             (tptr tuint) ::
                                                             nil) tint
                                                            cc_default))
                                                          ((Evar _b (tarray tuchar 8)) ::
                                                           (Econst_int (Int.repr 7) tuint) ::
                                                           (Eaddrof
                                                             (Evar _em tuint)
                                                             (tptr tuint)) ::
                                                           (Etempvar _hv (tptr (Tstruct __195 noattr))) ::
                                                           (Etempvar _dst (tptr tuchar)) ::
                                                           (Etempvar _cap tuint) ::
                                                           (Etempvar _pos (tptr tuint)) ::
                                                           nil))
                                                        (Sset __rc__3
                                                          (Etempvar _t'4 tint)))
                                                      (Sifthenelse (Ebinop One
                                                                    (Etempvar __rc__3 tint)
                                                                    (Econst_int (Int.repr 0) tint)
                                                                    tint)
                                                        (Sreturn (Some (Etempvar __rc__3 tint)))
                                                        Sskip))
                                                    Sbreak))))
                                            Sskip)
                                          (Ssequence
                                            (Sset _off
                                              (Efield
                                                (Ederef
                                                  (Etempvar _nd__1 (tptr (Tstruct __311 noattr)))
                                                  (Tstruct __311 noattr)) _b
                                                tuint))
                                            (Sset _cnt
                                              (Efield
                                                (Ederef
                                                  (Etempvar _nd__1 (tptr (Tstruct __311 noattr)))
                                                  (Tstruct __311 noattr)) _n
                                                tuint))))
                                        (Sifthenelse (Ebinop Oeq
                                                       (Etempvar _ch tuint)
                                                       (Econst_int (Int.repr 0) tuint)
                                                       tint)
                                          (Ssequence
                                            (Ssequence
                                              (Sset _t'15
                                                (Efield
                                                  (Ederef
                                                    (Etempvar _nd__1 (tptr (Tstruct __311 noattr)))
                                                    (Tstruct __311 noattr))
                                                  _tag tuchar))
                                              (Sassign
                                                (Ederef
                                                  (Ebinop Oadd
                                                    (Evar _b (tarray tuchar 8))
                                                    (Econst_int (Int.repr 0) tint)
                                                    (tptr tuchar)) tuchar)
                                                (Etempvar _t'15 tuchar)))
                                            (Ssequence
                                              (Sloop
                                                (Ssequence
                                                  (Ssequence
                                                    (Scall (Some _t'5)
                                                      (Evar _emit_b (Tfunction
                                                                    ((tptr tuchar) ::
                                                                    tuint ::
                                                                    (tptr tuint) ::
                                                                    (tptr (Tstruct __195 noattr)) ::
                                                                    (tptr tuchar) ::
                                                                    tuint ::
                                                                    (tptr tuint) ::
                                                                    nil) tint
                                                                    cc_default))
                                                      ((Evar _b (tarray tuchar 8)) ::
                                                       (Econst_int (Int.repr 1) tuint) ::
                                                       (Eaddrof
                                                         (Evar _em tuint)
                                                         (tptr tuint)) ::
                                                       (Etempvar _hv (tptr (Tstruct __195 noattr))) ::
                                                       (Etempvar _dst (tptr tuchar)) ::
                                                       (Etempvar _cap tuint) ::
                                                       (Etempvar _pos (tptr tuint)) ::
                                                       nil))
                                                    (Sset __rc__4
                                                      (Etempvar _t'5 tint)))
                                                  (Sifthenelse (Ebinop One
                                                                 (Etempvar __rc__4 tint)
                                                                 (Econst_int (Int.repr 0) tint)
                                                                 tint)
                                                    (Sreturn (Some (Etempvar __rc__4 tint)))
                                                    Sskip))
                                                Sbreak)
                                              (Ssequence
                                                (Sifthenelse (Ebinop Oge
                                                               (Etempvar _sp tuint)
                                                               (Ebinop Oadd
                                                                 (Econst_int (Int.repr 1024) tint)
                                                                 (Econst_int (Int.repr 12) tuint)
                                                                 tuint) tint)
                                                  (Sreturn (Some (Econst_int (Int.repr (-2)) tint)))
                                                  Sskip)
                                                (Ssequence
                                                  (Sassign
                                                    (Ederef
                                                      (Ebinop Oadd
                                                        (Efield
                                                          (Ederef
                                                            (Etempvar _st (tptr (Tstruct __337 noattr)))
                                                            (Tstruct __337 noattr))
                                                          _c_stk_ch
                                                          (tarray tuint 1040))
                                                        (Etempvar _top tuint)
                                                        (tptr tuint)) tuint)
                                                    (Econst_int (Int.repr 1) tuint))
                                                  (Ssequence
                                                    (Ssequence
                                                      (Ssequence
                                                        (Sset _t'14
                                                          (Efield
                                                            (Ederef
                                                              (Etempvar _nd__1 (tptr (Tstruct __311 noattr)))
                                                              (Tstruct __311 noattr))
                                                            _tag tuchar))
                                                        (Sifthenelse 
                                                          (Ebinop Oeq
                                                            (Etempvar _t'14 tuchar)
                                                            (Econst_int (Int.repr 19) tint)
                                                            tint)
                                                          (Sset _t'6
                                                            (Ecast
                                                              (Econst_int (Int.repr 1) tuint)
                                                              tuint))
                                                          (Sset _t'6
                                                            (Ecast
                                                              (Econst_int (Int.repr 0) tuint)
                                                              tuint))))
                                                      (Sassign
                                                        (Ederef
                                                          (Ebinop Oadd
                                                            (Efield
                                                              (Ederef
                                                                (Etempvar _st (tptr (Tstruct __337 noattr)))
                                                                (Tstruct __337 noattr))
                                                              _c_stk_k
                                                              (tarray tuint 1040))
                                                            (Etempvar _sp tuint)
                                                            (tptr tuint))
                                                          tuint)
                                                        (Etempvar _t'6 tuint)))
                                                    (Ssequence
                                                      (Ssequence
                                                        (Sset _t'13
                                                          (Efield
                                                            (Ederef
                                                              (Etempvar _nd__1 (tptr (Tstruct __311 noattr)))
                                                              (Tstruct __311 noattr))
                                                            _a tuint))
                                                        (Sassign
                                                          (Ederef
                                                            (Ebinop Oadd
                                                              (Efield
                                                                (Ederef
                                                                  (Etempvar _st (tptr (Tstruct __337 noattr)))
                                                                  (Tstruct __337 noattr))
                                                                _c_stk_id
                                                                (tarray tuint 1040))
                                                              (Etempvar _sp tuint)
                                                              (tptr tuint))
                                                            tuint)
                                                          (Etempvar _t'13 tuint)))
                                                      (Ssequence
                                                        (Ssequence
                                                          (Ssequence
                                                            (Sset _t'7
                                                              (Etempvar _sp tuint))
                                                            (Sset _sp
                                                              (Ebinop Oadd
                                                                (Etempvar _t'7 tuint)
                                                                (Econst_int (Int.repr 1) tint)
                                                                tuint)))
                                                          (Sassign
                                                            (Ederef
                                                              (Ebinop Oadd
                                                                (Efield
                                                                  (Ederef
                                                                    (Etempvar _st (tptr (Tstruct __337 noattr)))
                                                                    (Tstruct __337 noattr))
                                                                  _c_stk_ch
                                                                  (tarray tuint 1040))
                                                                (Etempvar _t'7 tuint)
                                                                (tptr tuint))
                                                              tuint)
                                                            (Econst_int (Int.repr 0) tuint)))
                                                        Scontinue)))))))
                                          (Ssequence
                                            (Sassign
                                              (Ederef
                                                (Ebinop Oadd
                                                  (Efield
                                                    (Ederef
                                                      (Etempvar _st (tptr (Tstruct __337 noattr)))
                                                      (Tstruct __337 noattr))
                                                    _c_stk_k
                                                    (tarray tuint 1040))
                                                  (Etempvar _top tuint)
                                                  (tptr tuint)) tuint)
                                              (Econst_int (Int.repr 1) tuint))
                                            (Ssequence
                                              (Ssequence
                                                (Sset _t'12
                                                  (Efield
                                                    (Ederef
                                                      (Etempvar _nd__1 (tptr (Tstruct __311 noattr)))
                                                      (Tstruct __311 noattr))
                                                    _b tuint))
                                                (Sassign
                                                  (Ederef
                                                    (Ebinop Oadd
                                                      (Efield
                                                        (Ederef
                                                          (Etempvar _st (tptr (Tstruct __337 noattr)))
                                                          (Tstruct __337 noattr))
                                                        _c_stk_id
                                                        (tarray tuint 1040))
                                                      (Etempvar _top tuint)
                                                      (tptr tuint)) tuint)
                                                  (Etempvar _t'12 tuint)))
                                              (Ssequence
                                                (Sassign
                                                  (Ederef
                                                    (Ebinop Oadd
                                                      (Efield
                                                        (Ederef
                                                          (Etempvar _st (tptr (Tstruct __337 noattr)))
                                                          (Tstruct __337 noattr))
                                                        _c_stk_ch
                                                        (tarray tuint 1040))
                                                      (Etempvar _top tuint)
                                                      (tptr tuint)) tuint)
                                                  (Econst_int (Int.repr 0) tuint))
                                                Scontinue))))))))))
                            (Sifthenelse (Ebinop Olt (Etempvar _ch tuint)
                                           (Etempvar _cnt tuint) tint)
                              (Ssequence
                                (Ssequence
                                  (Sifthenelse (Ebinop Oeq
                                                 (Ebinop Oadd
                                                   (Etempvar _ch tuint)
                                                   (Econst_int (Int.repr 1) tuint)
                                                   tuint)
                                                 (Etempvar _cnt tuint) tint)
                                    (Sset _t'9
                                      (Ecast (Etempvar _top tuint) tuint))
                                    (Sset _t'9
                                      (Ecast (Etempvar _sp tuint) tuint)))
                                  (Sset _tgt (Etempvar _t'9 tuint)))
                                (Ssequence
                                  (Sifthenelse (Ebinop Oeq
                                                 (Etempvar _tgt tuint)
                                                 (Etempvar _sp tuint) tint)
                                    (Ssequence
                                      (Sifthenelse (Ebinop Oge
                                                     (Etempvar _sp tuint)
                                                     (Ebinop Oadd
                                                       (Econst_int (Int.repr 1024) tint)
                                                       (Econst_int (Int.repr 12) tuint)
                                                       tuint) tint)
                                        (Sreturn (Some (Econst_int (Int.repr (-2)) tint)))
                                        Sskip)
                                      (Ssequence
                                        (Sassign
                                          (Ederef
                                            (Ebinop Oadd
                                              (Efield
                                                (Ederef
                                                  (Etempvar _st (tptr (Tstruct __337 noattr)))
                                                  (Tstruct __337 noattr))
                                                _c_stk_ch
                                                (tarray tuint 1040))
                                              (Etempvar _top tuint)
                                              (tptr tuint)) tuint)
                                          (Ebinop Oadd (Etempvar _ch tuint)
                                            (Econst_int (Int.repr 1) tuint)
                                            tuint))
                                        (Sset _sp
                                          (Ebinop Oadd (Etempvar _sp tuint)
                                            (Econst_int (Int.repr 1) tint)
                                            tuint))))
                                    Sskip)
                                  (Ssequence
                                    (Sassign
                                      (Ederef
                                        (Ebinop Oadd
                                          (Efield
                                            (Ederef
                                              (Etempvar _st (tptr (Tstruct __337 noattr)))
                                              (Tstruct __337 noattr))
                                            _c_stk_k (tarray tuint 1040))
                                          (Etempvar _tgt tuint) (tptr tuint))
                                        tuint)
                                      (Econst_int (Int.repr 0) tuint))
                                    (Ssequence
                                      (Ssequence
                                        (Sset _t'10
                                          (Ederef
                                            (Ebinop Oadd
                                              (Efield
                                                (Ederef
                                                  (Etempvar _st (tptr (Tstruct __337 noattr)))
                                                  (Tstruct __337 noattr))
                                                _ty_args
                                                (tarray tuint 2097152))
                                              (Ebinop Oadd
                                                (Etempvar _off tuint)
                                                (Etempvar _ch tuint) tuint)
                                              (tptr tuint)) tuint))
                                        (Sassign
                                          (Ederef
                                            (Ebinop Oadd
                                              (Efield
                                                (Ederef
                                                  (Etempvar _st (tptr (Tstruct __337 noattr)))
                                                  (Tstruct __337 noattr))
                                                _c_stk_id
                                                (tarray tuint 1040))
                                              (Etempvar _tgt tuint)
                                              (tptr tuint)) tuint)
                                          (Etempvar _t'10 tuint)))
                                      (Sassign
                                        (Ederef
                                          (Ebinop Oadd
                                            (Efield
                                              (Ederef
                                                (Etempvar _st (tptr (Tstruct __337 noattr)))
                                                (Tstruct __337 noattr))
                                              _c_stk_ch (tarray tuint 1040))
                                            (Etempvar _tgt tuint)
                                            (tptr tuint)) tuint)
                                        (Econst_int (Int.repr 0) tuint))))))
                              (Sset _sp
                                (Ebinop Osub (Etempvar _sp tuint)
                                  (Econst_int (Int.repr 1) tint) tuint)))))))))))
            (Sreturn (Some (Econst_int (Int.repr 0) tint)))))))))
|}.

Definition f_canon_term_hash := {|
  fn_return := tint;
  fn_callconv := cc_default;
  fn_params := ((_st, (tptr (Tstruct __337 noattr))) :: (_tm, tuint) ::
                (_out, (tptr (Tstruct __189 noattr))) :: nil);
  fn_vars := ((_hv, (Tstruct __195 noattr)) :: nil);
  fn_temps := ((__rc, tint) :: (__rc__1, tint) :: (_t'2, tint) ::
               (_t'1, tint) :: nil);
  fn_body :=
(Ssequence
  (Sloop
    (Ssequence
      (Ssequence
        (Scall (Some _t'1)
          (Evar _canon_emit (Tfunction
                              ((tptr (Tstruct __337 noattr)) :: tuint ::
                               tuint :: (tptr (Tstruct __195 noattr)) ::
                               (tptr tuchar) :: tuint :: (tptr tuint) :: nil)
                              tint cc_default))
          ((Etempvar _st (tptr (Tstruct __337 noattr))) ::
           (Econst_int (Int.repr 1) tuint) :: (Etempvar _tm tuint) ::
           (Ecast (Econst_int (Int.repr 0) tint) (tptr tvoid)) ::
           (Ecast (Econst_int (Int.repr 0) tint) (tptr tvoid)) ::
           (Econst_int (Int.repr 0) tuint) ::
           (Ecast (Econst_int (Int.repr 0) tint) (tptr tvoid)) :: nil))
        (Sset __rc (Etempvar _t'1 tint)))
      (Sifthenelse (Ebinop One (Etempvar __rc tint)
                     (Econst_int (Int.repr 0) tint) tint)
        (Sreturn (Some (Etempvar __rc tint)))
        Sskip))
    Sbreak)
  (Ssequence
    (Scall None
      (Evar _hv2_init (Tfunction
                        ((tptr (Tstruct __195 noattr)) :: (tptr tuchar) ::
                         tuint :: nil) tvoid cc_default))
      ((Eaddrof (Evar _hv (Tstruct __195 noattr))
         (tptr (Tstruct __195 noattr))) ::
       (Ecast (Evar ___stringlit_1 (tarray tschar 13)) (tptr tuchar)) ::
       (Econst_int (Int.repr 13) tuint) :: nil))
    (Ssequence
      (Sloop
        (Ssequence
          (Ssequence
            (Scall (Some _t'2)
              (Evar _canon_emit (Tfunction
                                  ((tptr (Tstruct __337 noattr)) :: tuint ::
                                   tuint :: (tptr (Tstruct __195 noattr)) ::
                                   (tptr tuchar) :: tuint :: (tptr tuint) ::
                                   nil) tint cc_default))
              ((Etempvar _st (tptr (Tstruct __337 noattr))) ::
               (Econst_int (Int.repr 1) tuint) :: (Etempvar _tm tuint) ::
               (Eaddrof (Evar _hv (Tstruct __195 noattr))
                 (tptr (Tstruct __195 noattr))) ::
               (Ecast (Econst_int (Int.repr 0) tint) (tptr tvoid)) ::
               (Econst_int (Int.repr 0) tuint) ::
               (Ecast (Econst_int (Int.repr 0) tint) (tptr tvoid)) :: nil))
            (Sset __rc__1 (Etempvar _t'2 tint)))
          (Sifthenelse (Ebinop One (Etempvar __rc__1 tint)
                         (Econst_int (Int.repr 0) tint) tint)
            (Sreturn (Some (Etempvar __rc__1 tint)))
            Sskip))
        Sbreak)
      (Ssequence
        (Scall None
          (Evar _hv2_final (Tfunction
                             ((tptr (Tstruct __195 noattr)) ::
                              (tptr tuchar) :: nil) tvoid cc_default))
          ((Eaddrof (Evar _hv (Tstruct __195 noattr))
             (tptr (Tstruct __195 noattr))) ::
           (Efield
             (Ederef (Etempvar _out (tptr (Tstruct __189 noattr)))
               (Tstruct __189 noattr)) _b (tarray tuchar 128)) :: nil))
        (Sreturn (Some (Econst_int (Int.repr 0) tint)))))))
|}.

Definition f_mem_wr := {|
  fn_return := tint;
  fn_callconv := cc_default;
  fn_params := ((_m, (tptr tuchar)) :: (_p, (tptr tuint)) ::
                (_s, (tptr tuchar)) :: (_n, tuint) :: nil);
  fn_vars := nil;
  fn_temps := ((_t'3, tuint) :: (_t'2, tuint) :: (_t'1, tuint) :: nil);
  fn_body :=
(Ssequence
  (Ssequence
    (Sset _t'3 (Ederef (Etempvar _p (tptr tuint)) tuint))
    (Sifthenelse (Ebinop Ogt (Etempvar _n tuint)
                   (Ebinop Osub (Econst_int (Int.repr 4194304) tint)
                     (Etempvar _t'3 tuint) tuint) tint)
      (Sreturn (Some (Econst_int (Int.repr (-2)) tint)))
      Sskip))
  (Ssequence
    (Ssequence
      (Sset _t'2 (Ederef (Etempvar _p (tptr tuint)) tuint))
      (Scall None
        (Evar _memcpy (Tfunction
                        ((tptr tvoid) :: (tptr tvoid) :: tulong :: nil)
                        (tptr tvoid) cc_default))
        ((Ebinop Oadd (Etempvar _m (tptr tuchar)) (Etempvar _t'2 tuint)
           (tptr tuchar)) :: (Etempvar _s (tptr tuchar)) ::
         (Etempvar _n tuint) :: nil)))
    (Ssequence
      (Ssequence
        (Sset _t'1 (Ederef (Etempvar _p (tptr tuint)) tuint))
        (Sassign (Ederef (Etempvar _p (tptr tuint)) tuint)
          (Ebinop Oadd (Etempvar _t'1 tuint) (Etempvar _n tuint) tuint)))
      (Sreturn (Some (Econst_int (Int.repr 0) tint))))))
|}.

Definition f_encode_pkg_mem := {|
  fn_return := tint;
  fn_callconv := cc_default;
  fn_params := ((_st, (tptr (Tstruct __337 noattr))) ::
                (_ctx, (tptr tuint)) :: (_n_ctx, tuint) :: (_claim, tuint) ::
                (_clen_out, (tptr tuint)) :: nil);
  fn_vars := ((_n_ct, tuint) :: (_n_cn, tuint) :: (_pos, tuint) ::
              (_b, (tarray tuchar 8)) :: nil);
  fn_temps := ((_i, tuint) :: (__rc, tint) :: (__rc__1, tint) ::
               (__rc__2, tint) :: (__rc__3, tint) ::
               (_ce, (tptr (Tstruct __315 noattr))) :: (__rc__4, tint) ::
               (__rc__5, tint) :: (__rc__6, tint) :: (__rc__7, tint) ::
               (__rc__8, tint) :: (_t'9, tint) :: (_t'8, tint) ::
               (_t'7, tint) :: (_t'6, tint) :: (_t'5, tint) ::
               (_t'4, tint) :: (_t'3, tint) :: (_t'2, tint) ::
               (_t'1, tint) :: (_t'23, tuint) :: (_t'22, tuint) ::
               (_t'21, tuint) :: (_t'20, tuint) :: (_t'19, tushort) ::
               (_t'18, tuint) :: (_t'17, tuint) :: (_t'16, tuint) ::
               (_t'15, tuint) :: (_t'14, tuint) :: (_t'13, tushort) ::
               (_t'12, tuint) :: (_t'11, tuint) :: (_t'10, tuint) :: nil);
  fn_body :=
(Ssequence
  (Sassign (Evar _n_ct tuint) (Econst_int (Int.repr 0) tuint))
  (Ssequence
    (Sassign (Evar _n_cn tuint) (Econst_int (Int.repr 0) tuint))
    (Ssequence
      (Sassign (Evar _pos tuint) (Econst_int (Int.repr 136) tuint))
      (Ssequence
        (Sloop
          (Ssequence
            (Ssequence
              (Scall (Some _t'1)
                (Evar _hol_collect_sig (Tfunction
                                         ((tptr (Tstruct __337 noattr)) ::
                                          (tptr tuint) :: tuint :: tuint ::
                                          (tptr tuint) :: (tptr tuint) ::
                                          nil) tint cc_default))
                ((Etempvar _st (tptr (Tstruct __337 noattr))) ::
                 (Etempvar _ctx (tptr tuint)) :: (Etempvar _n_ctx tuint) ::
                 (Etempvar _claim tuint) ::
                 (Eaddrof (Evar _n_ct tuint) (tptr tuint)) ::
                 (Eaddrof (Evar _n_cn tuint) (tptr tuint)) :: nil))
              (Sset __rc (Etempvar _t'1 tint)))
            (Sifthenelse (Ebinop One (Etempvar __rc tint)
                           (Econst_int (Int.repr 0) tint) tint)
              (Sreturn (Some (Etempvar __rc tint)))
              Sskip))
          Sbreak)
        (Ssequence
          (Ssequence
            (Sset _t'23 (Evar _n_ct tuint))
            (Scall None
              (Evar _le_wr32 (Tfunction ((tptr tuchar) :: tuint :: nil) tvoid
                               cc_default))
              ((Evar _b (tarray tuchar 8)) :: (Etempvar _t'23 tuint) :: nil)))
          (Ssequence
            (Sloop
              (Ssequence
                (Ssequence
                  (Scall (Some _t'2)
                    (Evar _mem_wr (Tfunction
                                    ((tptr tuchar) :: (tptr tuint) ::
                                     (tptr tuchar) :: tuint :: nil) tint
                                    cc_default))
                    ((Efield
                       (Ederef (Etempvar _st (tptr (Tstruct __337 noattr)))
                         (Tstruct __337 noattr)) _vm_mem
                       (tarray tuchar 8388608)) ::
                     (Eaddrof (Evar _pos tuint) (tptr tuint)) ::
                     (Evar _b (tarray tuchar 8)) ::
                     (Econst_int (Int.repr 4) tuint) :: nil))
                  (Sset __rc__1 (Etempvar _t'2 tint)))
                (Sifthenelse (Ebinop One (Etempvar __rc__1 tint)
                               (Econst_int (Int.repr 0) tint) tint)
                  (Sreturn (Some (Etempvar __rc__1 tint)))
                  Sskip))
              Sbreak)
            (Ssequence
              (Ssequence
                (Sset _i (Econst_int (Int.repr 0) tuint))
                (Sloop
                  (Ssequence
                    (Ssequence
                      (Sset _t'22 (Evar _n_ct tuint))
                      (Sifthenelse (Ebinop Olt (Etempvar _i tuint)
                                     (Etempvar _t'22 tuint) tint)
                        Sskip
                        Sbreak))
                    (Ssequence
                      (Ssequence
                        (Sset _t'20
                          (Ederef
                            (Ebinop Oadd
                              (Efield
                                (Ederef
                                  (Etempvar _st (tptr (Tstruct __337 noattr)))
                                  (Tstruct __337 noattr)) _sig_ct
                                (tarray tuint 16384)) (Etempvar _i tuint)
                              (tptr tuint)) tuint))
                        (Ssequence
                          (Sset _t'21
                            (Efield
                              (Ederef
                                (Ebinop Oadd
                                  (Efield
                                    (Ederef
                                      (Etempvar _st (tptr (Tstruct __337 noattr)))
                                      (Tstruct __337 noattr)) _ctors
                                    (tarray (Tstruct __313 noattr) 16384))
                                  (Etempvar _t'20 tuint)
                                  (tptr (Tstruct __313 noattr)))
                                (Tstruct __313 noattr)) _ext_id tuint))
                          (Scall None
                            (Evar _le_wr32 (Tfunction
                                             ((tptr tuchar) :: tuint :: nil)
                                             tvoid cc_default))
                            ((Evar _b (tarray tuchar 8)) ::
                             (Etempvar _t'21 tuint) :: nil))))
                      (Ssequence
                        (Ssequence
                          (Sset _t'18
                            (Ederef
                              (Ebinop Oadd
                                (Efield
                                  (Ederef
                                    (Etempvar _st (tptr (Tstruct __337 noattr)))
                                    (Tstruct __337 noattr)) _sig_ct
                                  (tarray tuint 16384)) (Etempvar _i tuint)
                                (tptr tuint)) tuint))
                          (Ssequence
                            (Sset _t'19
                              (Efield
                                (Ederef
                                  (Ebinop Oadd
                                    (Efield
                                      (Ederef
                                        (Etempvar _st (tptr (Tstruct __337 noattr)))
                                        (Tstruct __337 noattr)) _ctors
                                      (tarray (Tstruct __313 noattr) 16384))
                                    (Etempvar _t'18 tuint)
                                    (tptr (Tstruct __313 noattr)))
                                  (Tstruct __313 noattr)) _arity tushort))
                            (Scall None
                              (Evar _le_wr16 (Tfunction
                                               ((tptr tuchar) :: tushort ::
                                                nil) tvoid cc_default))
                              ((Ebinop Oadd (Evar _b (tarray tuchar 8))
                                 (Econst_int (Int.repr 4) tuint)
                                 (tptr tuchar)) ::
                               (Etempvar _t'19 tushort) :: nil))))
                        (Sloop
                          (Ssequence
                            (Ssequence
                              (Scall (Some _t'3)
                                (Evar _mem_wr (Tfunction
                                                ((tptr tuchar) ::
                                                 (tptr tuint) ::
                                                 (tptr tuchar) :: tuint ::
                                                 nil) tint cc_default))
                                ((Efield
                                   (Ederef
                                     (Etempvar _st (tptr (Tstruct __337 noattr)))
                                     (Tstruct __337 noattr)) _vm_mem
                                   (tarray tuchar 8388608)) ::
                                 (Eaddrof (Evar _pos tuint) (tptr tuint)) ::
                                 (Evar _b (tarray tuchar 8)) ::
                                 (Econst_int (Int.repr 6) tuint) :: nil))
                              (Sset __rc__2 (Etempvar _t'3 tint)))
                            (Sifthenelse (Ebinop One (Etempvar __rc__2 tint)
                                           (Econst_int (Int.repr 0) tint)
                                           tint)
                              (Sreturn (Some (Etempvar __rc__2 tint)))
                              Sskip))
                          Sbreak))))
                  (Sset _i
                    (Ebinop Oadd (Etempvar _i tuint)
                      (Econst_int (Int.repr 1) tint) tuint))))
              (Ssequence
                (Ssequence
                  (Sset _t'17 (Evar _n_cn tuint))
                  (Scall None
                    (Evar _le_wr32 (Tfunction ((tptr tuchar) :: tuint :: nil)
                                     tvoid cc_default))
                    ((Evar _b (tarray tuchar 8)) :: (Etempvar _t'17 tuint) ::
                     nil)))
                (Ssequence
                  (Sloop
                    (Ssequence
                      (Ssequence
                        (Scall (Some _t'4)
                          (Evar _mem_wr (Tfunction
                                          ((tptr tuchar) :: (tptr tuint) ::
                                           (tptr tuchar) :: tuint :: nil)
                                          tint cc_default))
                          ((Efield
                             (Ederef
                               (Etempvar _st (tptr (Tstruct __337 noattr)))
                               (Tstruct __337 noattr)) _vm_mem
                             (tarray tuchar 8388608)) ::
                           (Eaddrof (Evar _pos tuint) (tptr tuint)) ::
                           (Evar _b (tarray tuchar 8)) ::
                           (Econst_int (Int.repr 4) tuint) :: nil))
                        (Sset __rc__3 (Etempvar _t'4 tint)))
                      (Sifthenelse (Ebinop One (Etempvar __rc__3 tint)
                                     (Econst_int (Int.repr 0) tint) tint)
                        (Sreturn (Some (Etempvar __rc__3 tint)))
                        Sskip))
                    Sbreak)
                  (Ssequence
                    (Ssequence
                      (Sset _i (Econst_int (Int.repr 0) tuint))
                      (Sloop
                        (Ssequence
                          (Ssequence
                            (Sset _t'16 (Evar _n_cn tuint))
                            (Sifthenelse (Ebinop Olt (Etempvar _i tuint)
                                           (Etempvar _t'16 tuint) tint)
                              Sskip
                              Sbreak))
                          (Ssequence
                            (Ssequence
                              (Sset _t'15
                                (Ederef
                                  (Ebinop Oadd
                                    (Efield
                                      (Ederef
                                        (Etempvar _st (tptr (Tstruct __337 noattr)))
                                        (Tstruct __337 noattr)) _sig_cn
                                      (tarray tuint 131072))
                                    (Etempvar _i tuint) (tptr tuint)) tuint))
                              (Sset _ce
                                (Ebinop Oadd
                                  (Efield
                                    (Ederef
                                      (Etempvar _st (tptr (Tstruct __337 noattr)))
                                      (Tstruct __337 noattr)) _consts
                                    (tarray (Tstruct __315 noattr) 131072))
                                  (Etempvar _t'15 tuint)
                                  (tptr (Tstruct __315 noattr)))))
                            (Ssequence
                              (Ssequence
                                (Sset _t'14
                                  (Efield
                                    (Ederef
                                      (Etempvar _ce (tptr (Tstruct __315 noattr)))
                                      (Tstruct __315 noattr)) _ext_id tuint))
                                (Scall None
                                  (Evar _le_wr32 (Tfunction
                                                   ((tptr tuchar) :: tuint ::
                                                    nil) tvoid cc_default))
                                  ((Evar _b (tarray tuchar 8)) ::
                                   (Etempvar _t'14 tuint) :: nil)))
                              (Ssequence
                                (Ssequence
                                  (Sset _t'13
                                    (Efield
                                      (Ederef
                                        (Etempvar _ce (tptr (Tstruct __315 noattr)))
                                        (Tstruct __315 noattr)) _arity
                                      tushort))
                                  (Scall None
                                    (Evar _le_wr16 (Tfunction
                                                     ((tptr tuchar) ::
                                                      tushort :: nil) tvoid
                                                     cc_default))
                                    ((Ebinop Oadd (Evar _b (tarray tuchar 8))
                                       (Econst_int (Int.repr 4) tuint)
                                       (tptr tuchar)) ::
                                     (Etempvar _t'13 tushort) :: nil)))
                                (Ssequence
                                  (Sloop
                                    (Ssequence
                                      (Ssequence
                                        (Scall (Some _t'5)
                                          (Evar _mem_wr (Tfunction
                                                          ((tptr tuchar) ::
                                                           (tptr tuint) ::
                                                           (tptr tuchar) ::
                                                           tuint :: nil) tint
                                                          cc_default))
                                          ((Efield
                                             (Ederef
                                               (Etempvar _st (tptr (Tstruct __337 noattr)))
                                               (Tstruct __337 noattr))
                                             _vm_mem (tarray tuchar 8388608)) ::
                                           (Eaddrof (Evar _pos tuint)
                                             (tptr tuint)) ::
                                           (Evar _b (tarray tuchar 8)) ::
                                           (Econst_int (Int.repr 6) tuint) ::
                                           nil))
                                        (Sset __rc__4 (Etempvar _t'5 tint)))
                                      (Sifthenelse (Ebinop One
                                                     (Etempvar __rc__4 tint)
                                                     (Econst_int (Int.repr 0) tint)
                                                     tint)
                                        (Sreturn (Some (Etempvar __rc__4 tint)))
                                        Sskip))
                                    Sbreak)
                                  (Sloop
                                    (Ssequence
                                      (Ssequence
                                        (Ssequence
                                          (Sset _t'12
                                            (Efield
                                              (Ederef
                                                (Etempvar _ce (tptr (Tstruct __315 noattr)))
                                                (Tstruct __315 noattr)) _ty
                                              tuint))
                                          (Scall (Some _t'6)
                                            (Evar _canon_emit (Tfunction
                                                                ((tptr (Tstruct __337 noattr)) ::
                                                                 tuint ::
                                                                 tuint ::
                                                                 (tptr (Tstruct __195 noattr)) ::
                                                                 (tptr tuchar) ::
                                                                 tuint ::
                                                                 (tptr tuint) ::
                                                                 nil) tint
                                                                cc_default))
                                            ((Etempvar _st (tptr (Tstruct __337 noattr))) ::
                                             (Econst_int (Int.repr 0) tuint) ::
                                             (Etempvar _t'12 tuint) ::
                                             (Ecast
                                               (Econst_int (Int.repr 0) tint)
                                               (tptr tvoid)) ::
                                             (Efield
                                               (Ederef
                                                 (Etempvar _st (tptr (Tstruct __337 noattr)))
                                                 (Tstruct __337 noattr))
                                               _vm_mem
                                               (tarray tuchar 8388608)) ::
                                             (Econst_int (Int.repr 4194304) tint) ::
                                             (Eaddrof (Evar _pos tuint)
                                               (tptr tuint)) :: nil)))
                                        (Sset __rc__5 (Etempvar _t'6 tint)))
                                      (Sifthenelse (Ebinop One
                                                     (Etempvar __rc__5 tint)
                                                     (Econst_int (Int.repr 0) tint)
                                                     tint)
                                        (Sreturn (Some (Etempvar __rc__5 tint)))
                                        Sskip))
                                    Sbreak))))))
                        (Sset _i
                          (Ebinop Oadd (Etempvar _i tuint)
                            (Econst_int (Int.repr 1) tint) tuint))))
                    (Ssequence
                      (Scall None
                        (Evar _le_wr32 (Tfunction
                                         ((tptr tuchar) :: tuint :: nil)
                                         tvoid cc_default))
                        ((Evar _b (tarray tuchar 8)) ::
                         (Etempvar _n_ctx tuint) :: nil))
                      (Ssequence
                        (Sloop
                          (Ssequence
                            (Ssequence
                              (Scall (Some _t'7)
                                (Evar _mem_wr (Tfunction
                                                ((tptr tuchar) ::
                                                 (tptr tuint) ::
                                                 (tptr tuchar) :: tuint ::
                                                 nil) tint cc_default))
                                ((Efield
                                   (Ederef
                                     (Etempvar _st (tptr (Tstruct __337 noattr)))
                                     (Tstruct __337 noattr)) _vm_mem
                                   (tarray tuchar 8388608)) ::
                                 (Eaddrof (Evar _pos tuint) (tptr tuint)) ::
                                 (Evar _b (tarray tuchar 8)) ::
                                 (Econst_int (Int.repr 4) tuint) :: nil))
                              (Sset __rc__6 (Etempvar _t'7 tint)))
                            (Sifthenelse (Ebinop One (Etempvar __rc__6 tint)
                                           (Econst_int (Int.repr 0) tint)
                                           tint)
                              (Sreturn (Some (Etempvar __rc__6 tint)))
                              Sskip))
                          Sbreak)
                        (Ssequence
                          (Ssequence
                            (Sset _i (Econst_int (Int.repr 0) tuint))
                            (Sloop
                              (Ssequence
                                (Sifthenelse (Ebinop Olt (Etempvar _i tuint)
                                               (Etempvar _n_ctx tuint) tint)
                                  Sskip
                                  Sbreak)
                                (Sloop
                                  (Ssequence
                                    (Ssequence
                                      (Ssequence
                                        (Sset _t'11
                                          (Ederef
                                            (Ebinop Oadd
                                              (Etempvar _ctx (tptr tuint))
                                              (Etempvar _i tuint)
                                              (tptr tuint)) tuint))
                                        (Scall (Some _t'8)
                                          (Evar _canon_emit (Tfunction
                                                              ((tptr (Tstruct __337 noattr)) ::
                                                               tuint ::
                                                               tuint ::
                                                               (tptr (Tstruct __195 noattr)) ::
                                                               (tptr tuchar) ::
                                                               tuint ::
                                                               (tptr tuint) ::
                                                               nil) tint
                                                              cc_default))
                                          ((Etempvar _st (tptr (Tstruct __337 noattr))) ::
                                           (Econst_int (Int.repr 1) tuint) ::
                                           (Etempvar _t'11 tuint) ::
                                           (Ecast
                                             (Econst_int (Int.repr 0) tint)
                                             (tptr tvoid)) ::
                                           (Efield
                                             (Ederef
                                               (Etempvar _st (tptr (Tstruct __337 noattr)))
                                               (Tstruct __337 noattr))
                                             _vm_mem (tarray tuchar 8388608)) ::
                                           (Econst_int (Int.repr 4194304) tint) ::
                                           (Eaddrof (Evar _pos tuint)
                                             (tptr tuint)) :: nil)))
                                      (Sset __rc__7 (Etempvar _t'8 tint)))
                                    (Sifthenelse (Ebinop One
                                                   (Etempvar __rc__7 tint)
                                                   (Econst_int (Int.repr 0) tint)
                                                   tint)
                                      (Sreturn (Some (Etempvar __rc__7 tint)))
                                      Sskip))
                                  Sbreak))
                              (Sset _i
                                (Ebinop Oadd (Etempvar _i tuint)
                                  (Econst_int (Int.repr 1) tint) tuint))))
                          (Ssequence
                            (Sloop
                              (Ssequence
                                (Ssequence
                                  (Scall (Some _t'9)
                                    (Evar _canon_emit (Tfunction
                                                        ((tptr (Tstruct __337 noattr)) ::
                                                         tuint :: tuint ::
                                                         (tptr (Tstruct __195 noattr)) ::
                                                         (tptr tuchar) ::
                                                         tuint ::
                                                         (tptr tuint) :: nil)
                                                        tint cc_default))
                                    ((Etempvar _st (tptr (Tstruct __337 noattr))) ::
                                     (Econst_int (Int.repr 1) tuint) ::
                                     (Etempvar _claim tuint) ::
                                     (Ecast (Econst_int (Int.repr 0) tint)
                                       (tptr tvoid)) ::
                                     (Efield
                                       (Ederef
                                         (Etempvar _st (tptr (Tstruct __337 noattr)))
                                         (Tstruct __337 noattr)) _vm_mem
                                       (tarray tuchar 8388608)) ::
                                     (Econst_int (Int.repr 4194304) tint) ::
                                     (Eaddrof (Evar _pos tuint) (tptr tuint)) ::
                                     nil))
                                  (Sset __rc__8 (Etempvar _t'9 tint)))
                                (Sifthenelse (Ebinop One
                                               (Etempvar __rc__8 tint)
                                               (Econst_int (Int.repr 0) tint)
                                               tint)
                                  (Sreturn (Some (Etempvar __rc__8 tint)))
                                  Sskip))
                              Sbreak)
                            (Ssequence
                              (Ssequence
                                (Sset _t'10 (Evar _pos tuint))
                                (Sassign
                                  (Ederef (Etempvar _clen_out (tptr tuint))
                                    tuint)
                                  (Ebinop Osub (Etempvar _t'10 tuint)
                                    (Econst_int (Int.repr 136) tuint) tuint)))
                              (Sreturn (Some (Econst_int (Int.repr 0) tint))))))))))))))))))
|}.

Definition f_check_hdr := {|
  fn_return := tint;
  fn_callconv := cc_default;
  fn_params := ((_b, (tptr tuchar)) :: (_l, tuint) :: (_p, (tptr tuint)) ::
                (_m, (tptr tschar)) :: nil);
  fn_vars := nil;
  fn_temps := ((_t'6, tint) :: (_t'5, tint) :: (_t'4, tint) ::
               (_t'3, tint) :: (_t'2, tint) :: (_t'1, tint) ::
               (_t'10, tuchar) :: (_t'9, tuchar) :: (_t'8, tuchar) ::
               (_t'7, tuchar) :: nil);
  fn_body :=
(Ssequence
  (Sifthenelse (Ebinop Ogt (Etempvar _l tuint)
                 (Econst_int (Int.repr 16777216) tint) tint)
    (Sreturn (Some (Econst_int (Int.repr (-2)) tint)))
    (Ssequence
      (Ssequence
        (Ssequence
          (Ssequence
            (Ssequence
              (Sifthenelse (Ebinop Olt (Etempvar _l tuint)
                             (Econst_int (Int.repr 8) tuint) tint)
                (Sset _t'1 (Econst_int (Int.repr 1) tint))
                (Ssequence
                  (Scall (Some _t'2)
                    (Evar _memcmp (Tfunction
                                    ((tptr tvoid) :: (tptr tvoid) ::
                                     tulong :: nil) tint cc_default))
                    ((Etempvar _b (tptr tuchar)) ::
                     (Etempvar _m (tptr tschar)) ::
                     (Econst_int (Int.repr 4) tuint) :: nil))
                  (Sset _t'1
                    (Ecast
                      (Ebinop One (Etempvar _t'2 tint)
                        (Econst_int (Int.repr 0) tint) tint) tbool))))
              (Sifthenelse (Etempvar _t'1 tint)
                (Sset _t'3 (Econst_int (Int.repr 1) tint))
                (Ssequence
                  (Sset _t'10
                    (Ederef
                      (Ebinop Oadd (Etempvar _b (tptr tuchar))
                        (Econst_int (Int.repr 4) tint) (tptr tuchar)) tuchar))
                  (Sset _t'3
                    (Ecast
                      (Ebinop One (Etempvar _t'10 tuchar)
                        (Econst_int (Int.repr 2) tuint) tint) tbool)))))
            (Sifthenelse (Etempvar _t'3 tint)
              (Sset _t'4 (Econst_int (Int.repr 1) tint))
              (Ssequence
                (Sset _t'9
                  (Ederef
                    (Ebinop Oadd (Etempvar _b (tptr tuchar))
                      (Econst_int (Int.repr 5) tint) (tptr tuchar)) tuchar))
                (Sset _t'4
                  (Ecast
                    (Ebinop One (Etempvar _t'9 tuchar)
                      (Econst_int (Int.repr 2) tuint) tint) tbool)))))
          (Sifthenelse (Etempvar _t'4 tint)
            (Sset _t'5 (Econst_int (Int.repr 1) tint))
            (Ssequence
              (Sset _t'8
                (Ederef
                  (Ebinop Oadd (Etempvar _b (tptr tuchar))
                    (Econst_int (Int.repr 6) tint) (tptr tuchar)) tuchar))
              (Sset _t'5 (Ecast (Etempvar _t'8 tuchar) tbool)))))
        (Sifthenelse (Etempvar _t'5 tint)
          (Sset _t'6 (Econst_int (Int.repr 1) tint))
          (Ssequence
            (Sset _t'7
              (Ederef
                (Ebinop Oadd (Etempvar _b (tptr tuchar))
                  (Econst_int (Int.repr 7) tint) (tptr tuchar)) tuchar))
            (Sset _t'6 (Ecast (Etempvar _t'7 tuchar) tbool)))))
      (Sifthenelse (Etempvar _t'6 tint)
        (Sreturn (Some (Econst_int (Int.repr (-1)) tint)))
        Sskip)))
  (Ssequence
    (Sassign (Ederef (Etempvar _p (tptr tuint)) tuint)
      (Econst_int (Int.repr 8) tuint))
    (Sreturn (Some (Econst_int (Int.repr 0) tint)))))
|}.

Definition f_decode_records := {|
  fn_return := tint;
  fn_callconv := cc_default;
  fn_params := ((_st, (tptr (Tstruct __337 noattr))) ::
                (_b, (tptr tuchar)) :: (_l, tuint) :: (_p, (tptr tuint)) ::
                (_allow_ops, tint) :: nil);
  fn_vars := ((_n_rec, tuint) :: (_a, tuint) :: (_c, tuint) ::
              (_out, tuint) :: (_n, tushort) :: (_tag, tuchar) ::
              (_v, tushort) :: (_args, (tarray tuint 64)) :: nil);
  fn_temps := ((_i, tuint) :: (_last_op, tint) :: (__rc, tint) ::
               (__rc__1, tint) :: (__rc__2, tint) :: (__rc__3, tint) ::
               (_j, tuint) :: (_idx, tuint) :: (__rc__4, tint) ::
               (__rc__5, tint) :: (__rc__6, tint) :: (__rc__7, tint) ::
               (__rc__8, tint) :: (__rc__9, tint) :: (__rc__10, tint) ::
               (__rc__11, tint) :: (__rc__12, tint) :: (_t'32, tint) ::
               (_t'31, tint) :: (_t'30, tint) :: (_t'29, tint) ::
               (_t'28, tint) :: (_t'27, tint) :: (_t'26, tint) ::
               (_t'25, tuint) :: (_t'24, tint) :: (_t'23, tint) ::
               (_t'22, tint) :: (_t'21, tint) :: (_t'20, tint) ::
               (_t'19, tint) :: (_t'18, tuint) :: (_t'17, tint) ::
               (_t'16, tuint) :: (_t'15, tint) :: (_t'14, tuint) ::
               (_t'13, tuint) :: (_t'12, tuint) :: (_t'11, tint) ::
               (_t'10, tint) :: (_t'9, tint) :: (_t'8, tuint) ::
               (_t'7, tint) :: (_t'6, tint) :: (_t'5, tint) ::
               (_t'4, tint) :: (_t'3, tuint) :: (_t'2, tuint) ::
               (_t'1, tuint) :: (_t'91, tuint) :: (_t'90, tuint) ::
               (_t'89, tushort) :: (_t'88, tuint) :: (_t'87, tuint) ::
               (_t'86, tuchar) :: (_t'85, tuchar) :: (_t'84, tushort) ::
               (_t'83, tushort) :: (_t'82, tuint) :: (_t'81, tuint) ::
               (_t'80, tuint) :: (_t'79, tuint) :: (_t'78, tuint) ::
               (_t'77, tuint) :: (_t'76, tuchar) :: (_t'75, tushort) ::
               (_t'74, tuint) :: (_t'73, tuint) :: (_t'72, tushort) ::
               (_t'71, tuint) :: (_t'70, tuint) :: (_t'69, tuchar) ::
               (_t'68, tuchar) :: (_t'67, tuchar) :: (_t'66, tuchar) ::
               (_t'65, tuchar) :: (_t'64, tuint) :: (_t'63, tuint) ::
               (_t'62, tuint) :: (_t'61, tuint) :: (_t'60, tuint) ::
               (_t'59, tuint) :: (_t'58, tuint) :: (_t'57, tuint) ::
               (_t'56, tuint) :: (_t'55, tuint) :: (_t'54, tuint) ::
               (_t'53, tuint) :: (_t'52, tuint) :: (_t'51, tuint) ::
               (_t'50, tuint) :: (_t'49, tuint) :: (_t'48, tuint) ::
               (_t'47, tuint) :: (_t'46, tuint) :: (_t'45, tuint) ::
               (_t'44, tuchar) :: (_t'43, tuint) :: (_t'42, tuint) ::
               (_t'41, tuchar) :: (_t'40, tuint) :: (_t'39, tuint) ::
               (_t'38, tuchar) :: (_t'37, tuchar) :: (_t'36, tuchar) ::
               (_t'35, tuint) :: (_t'34, tuchar) :: (_t'33, tuint) :: nil);
  fn_body :=
(Ssequence
  (Sset _last_op (Econst_int (Int.repr 0) tint))
  (Ssequence
    (Ssequence
      (Ssequence
        (Ssequence
          (Ssequence
            (Ssequence
              (Ssequence
                (Sset _t'1 (Ecast (Econst_int (Int.repr 0) tuint) tuint))
                (Sassign
                  (Efield
                    (Ederef (Etempvar _st (tptr (Tstruct __337 noattr)))
                      (Tstruct __337 noattr)) _n_hyps tuint)
                  (Etempvar _t'1 tuint)))
              (Sset _t'2 (Ecast (Etempvar _t'1 tuint) tuint)))
            (Sassign
              (Efield
                (Ederef (Etempvar _st (tptr (Tstruct __337 noattr)))
                  (Tstruct __337 noattr)) _n_steps tuint)
              (Etempvar _t'2 tuint)))
          (Sset _t'3 (Ecast (Etempvar _t'2 tuint) tuint)))
        (Sassign
          (Efield
            (Ederef (Etempvar _st (tptr (Tstruct __337 noattr)))
              (Tstruct __337 noattr)) _n_pool_tm tuint)
          (Etempvar _t'3 tuint)))
      (Sassign
        (Efield
          (Ederef (Etempvar _st (tptr (Tstruct __337 noattr)))
            (Tstruct __337 noattr)) _n_pool_ty tuint) (Etempvar _t'3 tuint)))
    (Ssequence
      (Sloop
        (Ssequence
          (Ssequence
            (Scall (Some _t'4)
              (Evar _rd_u32 (Tfunction
                              ((tptr tuchar) :: tuint :: (tptr tuint) ::
                               (tptr tuint) :: nil) tint cc_default))
              ((Etempvar _b (tptr tuchar)) :: (Etempvar _l tuint) ::
               (Etempvar _p (tptr tuint)) ::
               (Eaddrof (Evar _n_rec tuint) (tptr tuint)) :: nil))
            (Sset __rc (Etempvar _t'4 tint)))
          (Sifthenelse (Ebinop One (Etempvar __rc tint)
                         (Econst_int (Int.repr 0) tint) tint)
            (Sreturn (Some (Etempvar __rc tint)))
            Sskip))
        Sbreak)
      (Ssequence
        (Ssequence
          (Sset _t'91 (Evar _n_rec tuint))
          (Sifthenelse (Ebinop Ogt (Etempvar _t'91 tuint)
                         (Econst_int (Int.repr 4194304) tint) tint)
            (Sreturn (Some (Econst_int (Int.repr (-2)) tint)))
            Sskip))
        (Ssequence
          (Ssequence
            (Sset _i (Econst_int (Int.repr 0) tuint))
            (Sloop
              (Ssequence
                (Ssequence
                  (Sset _t'90 (Evar _n_rec tuint))
                  (Sifthenelse (Ebinop Olt (Etempvar _i tuint)
                                 (Etempvar _t'90 tuint) tint)
                    Sskip
                    Sbreak))
                (Ssequence
                  (Sloop
                    (Ssequence
                      (Ssequence
                        (Scall (Some _t'5)
                          (Evar _rd_u8 (Tfunction
                                         ((tptr tuchar) :: tuint ::
                                          (tptr tuint) :: (tptr tuchar) ::
                                          nil) tint cc_default))
                          ((Etempvar _b (tptr tuchar)) ::
                           (Etempvar _l tuint) ::
                           (Etempvar _p (tptr tuint)) ::
                           (Eaddrof (Evar _tag tuchar) (tptr tuchar)) :: nil))
                        (Sset __rc__1 (Etempvar _t'5 tint)))
                      (Sifthenelse (Ebinop One (Etempvar __rc__1 tint)
                                     (Econst_int (Int.repr 0) tint) tint)
                        (Sreturn (Some (Etempvar __rc__1 tint)))
                        Sskip))
                    Sbreak)
                  (Ssequence
                    (Sset _t'34 (Evar _tag tuchar))
                    (Sifthenelse (Ebinop Oeq (Etempvar _t'34 tuchar)
                                   (Econst_int (Int.repr 0) tint) tint)
                      (Ssequence
                        (Sloop
                          (Ssequence
                            (Ssequence
                              (Scall (Some _t'6)
                                (Evar _rd_u16 (Tfunction
                                                ((tptr tuchar) :: tuint ::
                                                 (tptr tuint) ::
                                                 (tptr tushort) :: nil) tint
                                                cc_default))
                                ((Etempvar _b (tptr tuchar)) ::
                                 (Etempvar _l tuint) ::
                                 (Etempvar _p (tptr tuint)) ::
                                 (Eaddrof (Evar _v tushort) (tptr tushort)) ::
                                 nil))
                              (Sset __rc__2 (Etempvar _t'6 tint)))
                            (Sifthenelse (Ebinop One (Etempvar __rc__2 tint)
                                           (Econst_int (Int.repr 0) tint)
                                           tint)
                              (Sreturn (Some (Etempvar __rc__2 tint)))
                              Sskip))
                          Sbreak)
                        (Ssequence
                          (Sloop
                            (Ssequence
                              (Ssequence
                                (Ssequence
                                  (Sset _t'89 (Evar _v tushort))
                                  (Scall (Some _t'7)
                                    (Evar _hol_mk_ty (Tfunction
                                                       ((tptr (Tstruct __337 noattr)) ::
                                                        tuchar :: tuint ::
                                                        (tptr tuint) ::
                                                        tushort ::
                                                        (tptr tuint) :: nil)
                                                       tint cc_default))
                                    ((Etempvar _st (tptr (Tstruct __337 noattr))) ::
                                     (Econst_int (Int.repr 0) tint) ::
                                     (Etempvar _t'89 tushort) ::
                                     (Ecast (Econst_int (Int.repr 0) tint)
                                       (tptr tvoid)) ::
                                     (Econst_int (Int.repr 0) tuint) ::
                                     (Eaddrof (Evar _out tuint) (tptr tuint)) ::
                                     nil)))
                                (Sset __rc__3 (Etempvar _t'7 tint)))
                              (Sifthenelse (Ebinop One
                                             (Etempvar __rc__3 tint)
                                             (Econst_int (Int.repr 0) tint)
                                             tint)
                                (Sreturn (Some (Etempvar __rc__3 tint)))
                                Sskip))
                            Sbreak)
                          (Ssequence
                            (Sset _t'87
                              (Efield
                                (Ederef
                                  (Etempvar _st (tptr (Tstruct __337 noattr)))
                                  (Tstruct __337 noattr)) _n_pool_ty tuint))
                            (Sifthenelse (Ebinop Oge (Etempvar _t'87 tuint)
                                           (Econst_int (Int.repr 4194304) tint)
                                           tint)
                              (Sreturn (Some (Econst_int (Int.repr (-2)) tint)))
                              (Ssequence
                                (Ssequence
                                  (Ssequence
                                    (Sset _t'8
                                      (Efield
                                        (Ederef
                                          (Etempvar _st (tptr (Tstruct __337 noattr)))
                                          (Tstruct __337 noattr)) _n_pool_ty
                                        tuint))
                                    (Sassign
                                      (Efield
                                        (Ederef
                                          (Etempvar _st (tptr (Tstruct __337 noattr)))
                                          (Tstruct __337 noattr)) _n_pool_ty
                                        tuint)
                                      (Ebinop Oadd (Etempvar _t'8 tuint)
                                        (Econst_int (Int.repr 1) tint) tuint)))
                                  (Ssequence
                                    (Sset _t'88 (Evar _out tuint))
                                    (Sassign
                                      (Ederef
                                        (Ebinop Oadd
                                          (Efield
                                            (Ederef
                                              (Etempvar _st (tptr (Tstruct __337 noattr)))
                                              (Tstruct __337 noattr))
                                            _pool_ty (tarray tuint 4194304))
                                          (Etempvar _t'8 tuint) (tptr tuint))
                                        tuint) (Etempvar _t'88 tuint))))
                                (Sset _last_op
                                  (Econst_int (Int.repr 0) tint)))))))
                      (Ssequence
                        (Ssequence
                          (Sset _t'85 (Evar _tag tuchar))
                          (Sifthenelse (Ebinop Oeq (Etempvar _t'85 tuchar)
                                         (Econst_int (Int.repr 1) tint) tint)
                            (Sset _t'30 (Econst_int (Int.repr 1) tint))
                            (Ssequence
                              (Sset _t'86 (Evar _tag tuchar))
                              (Sset _t'30
                                (Ecast
                                  (Ebinop Oeq (Etempvar _t'86 tuchar)
                                    (Econst_int (Int.repr 18) tint) tint)
                                  tbool)))))
                        (Sifthenelse (Etempvar _t'30 tint)
                          (Ssequence
                            (Sloop
                              (Ssequence
                                (Ssequence
                                  (Scall (Some _t'9)
                                    (Evar _rd_u32 (Tfunction
                                                    ((tptr tuchar) ::
                                                     tuint :: (tptr tuint) ::
                                                     (tptr tuint) :: nil)
                                                    tint cc_default))
                                    ((Etempvar _b (tptr tuchar)) ::
                                     (Etempvar _l tuint) ::
                                     (Etempvar _p (tptr tuint)) ::
                                     (Eaddrof (Evar _a tuint) (tptr tuint)) ::
                                     nil))
                                  (Sset __rc__4 (Etempvar _t'9 tint)))
                                (Sifthenelse (Ebinop One
                                               (Etempvar __rc__4 tint)
                                               (Econst_int (Int.repr 0) tint)
                                               tint)
                                  (Sreturn (Some (Etempvar __rc__4 tint)))
                                  Sskip))
                              Sbreak)
                            (Ssequence
                              (Sloop
                                (Ssequence
                                  (Ssequence
                                    (Scall (Some _t'10)
                                      (Evar _rd_u16 (Tfunction
                                                      ((tptr tuchar) ::
                                                       tuint ::
                                                       (tptr tuint) ::
                                                       (tptr tushort) :: nil)
                                                      tint cc_default))
                                      ((Etempvar _b (tptr tuchar)) ::
                                       (Etempvar _l tuint) ::
                                       (Etempvar _p (tptr tuint)) ::
                                       (Eaddrof (Evar _n tushort)
                                         (tptr tushort)) :: nil))
                                    (Sset __rc__5 (Etempvar _t'10 tint)))
                                  (Sifthenelse (Ebinop One
                                                 (Etempvar __rc__5 tint)
                                                 (Econst_int (Int.repr 0) tint)
                                                 tint)
                                    (Sreturn (Some (Etempvar __rc__5 tint)))
                                    Sskip))
                                Sbreak)
                              (Ssequence
                                (Ssequence
                                  (Sset _t'84 (Evar _n tushort))
                                  (Sifthenelse (Ebinop Ogt
                                                 (Etempvar _t'84 tushort)
                                                 (Econst_int (Int.repr 64) tint)
                                                 tint)
                                    (Sreturn (Some (Econst_int (Int.repr (-2)) tint)))
                                    Sskip))
                                (Ssequence
                                  (Ssequence
                                    (Sset _j (Econst_int (Int.repr 0) tuint))
                                    (Sloop
                                      (Ssequence
                                        (Ssequence
                                          (Sset _t'83 (Evar _n tushort))
                                          (Sifthenelse (Ebinop Olt
                                                         (Etempvar _j tuint)
                                                         (Etempvar _t'83 tushort)
                                                         tint)
                                            Sskip
                                            Sbreak))
                                        (Ssequence
                                          (Sloop
                                            (Ssequence
                                              (Ssequence
                                                (Scall (Some _t'11)
                                                  (Evar _rd_u32 (Tfunction
                                                                  ((tptr tuchar) ::
                                                                   tuint ::
                                                                   (tptr tuint) ::
                                                                   (tptr tuint) ::
                                                                   nil) tint
                                                                  cc_default))
                                                  ((Etempvar _b (tptr tuchar)) ::
                                                   (Etempvar _l tuint) ::
                                                   (Etempvar _p (tptr tuint)) ::
                                                   (Eaddrof (Evar _c tuint)
                                                     (tptr tuint)) :: nil))
                                                (Sset __rc__6
                                                  (Etempvar _t'11 tint)))
                                              (Sifthenelse (Ebinop One
                                                             (Etempvar __rc__6 tint)
                                                             (Econst_int (Int.repr 0) tint)
                                                             tint)
                                                (Sreturn (Some (Etempvar __rc__6 tint)))
                                                Sskip))
                                            Sbreak)
                                          (Ssequence
                                            (Ssequence
                                              (Sset _t'81 (Evar _c tuint))
                                              (Ssequence
                                                (Sset _t'82
                                                  (Efield
                                                    (Ederef
                                                      (Etempvar _st (tptr (Tstruct __337 noattr)))
                                                      (Tstruct __337 noattr))
                                                    _n_pool_ty tuint))
                                                (Sifthenelse (Ebinop Oge
                                                               (Etempvar _t'81 tuint)
                                                               (Etempvar _t'82 tuint)
                                                               tint)
                                                  (Sreturn (Some (Econst_int (Int.repr (-1)) tint)))
                                                  Sskip)))
                                            (Ssequence
                                              (Sset _t'79 (Evar _c tuint))
                                              (Ssequence
                                                (Sset _t'80
                                                  (Ederef
                                                    (Ebinop Oadd
                                                      (Efield
                                                        (Ederef
                                                          (Etempvar _st (tptr (Tstruct __337 noattr)))
                                                          (Tstruct __337 noattr))
                                                        _pool_ty
                                                        (tarray tuint 4194304))
                                                      (Etempvar _t'79 tuint)
                                                      (tptr tuint)) tuint))
                                                (Sassign
                                                  (Ederef
                                                    (Ebinop Oadd
                                                      (Evar _args (tarray tuint 64))
                                                      (Etempvar _j tuint)
                                                      (tptr tuint)) tuint)
                                                  (Etempvar _t'80 tuint)))))))
                                      (Sset _j
                                        (Ebinop Oadd (Etempvar _j tuint)
                                          (Econst_int (Int.repr 1) tint)
                                          tuint))))
                                  (Ssequence
                                    (Ssequence
                                      (Ssequence
                                        (Sset _t'76 (Evar _tag tuchar))
                                        (Sifthenelse (Ebinop Oeq
                                                       (Etempvar _t'76 tuchar)
                                                       (Econst_int (Int.repr 1) tint)
                                                       tint)
                                          (Ssequence
                                            (Ssequence
                                              (Sset _t'78 (Evar _a tuint))
                                              (Scall (Some _t'13)
                                                (Evar _hol_find_ctor 
                                                (Tfunction
                                                  ((tptr (Tstruct __337 noattr)) ::
                                                   tuint :: nil) tuint
                                                  cc_default))
                                                ((Etempvar _st (tptr (Tstruct __337 noattr))) ::
                                                 (Etempvar _t'78 tuint) ::
                                                 nil)))
                                            (Sset _t'12
                                              (Ecast (Etempvar _t'13 tuint)
                                                tuint)))
                                          (Ssequence
                                            (Ssequence
                                              (Sset _t'77 (Evar _a tuint))
                                              (Scall (Some _t'14)
                                                (Evar _hol_find_const 
                                                (Tfunction
                                                  ((tptr (Tstruct __337 noattr)) ::
                                                   tuint :: nil) tuint
                                                  cc_default))
                                                ((Etempvar _st (tptr (Tstruct __337 noattr))) ::
                                                 (Etempvar _t'77 tuint) ::
                                                 nil)))
                                            (Sset _t'12
                                              (Ecast (Etempvar _t'14 tuint)
                                                tuint)))))
                                      (Sset _idx (Etempvar _t'12 tuint)))
                                    (Ssequence
                                      (Sifthenelse (Ebinop Oeq
                                                     (Etempvar _idx tuint)
                                                     (Econst_int (Int.repr (-1)) tuint)
                                                     tint)
                                        (Sreturn (Some (Econst_int (Int.repr (-3)) tint)))
                                        Sskip)
                                      (Ssequence
                                        (Ssequence
                                          (Sset _t'69 (Evar _tag tuchar))
                                          (Sifthenelse (Ebinop Oeq
                                                         (Etempvar _t'69 tuchar)
                                                         (Econst_int (Int.repr 1) tint)
                                                         tint)
                                            (Ssequence
                                              (Sloop
                                                (Ssequence
                                                  (Ssequence
                                                    (Ssequence
                                                      (Sset _t'75
                                                        (Evar _n tushort))
                                                      (Scall (Some _t'15)
                                                        (Evar _hol_mk_ty 
                                                        (Tfunction
                                                          ((tptr (Tstruct __337 noattr)) ::
                                                           tuchar :: tuint ::
                                                           (tptr tuint) ::
                                                           tushort ::
                                                           (tptr tuint) ::
                                                           nil) tint
                                                          cc_default))
                                                        ((Etempvar _st (tptr (Tstruct __337 noattr))) ::
                                                         (Econst_int (Int.repr 1) tint) ::
                                                         (Etempvar _idx tuint) ::
                                                         (Evar _args (tarray tuint 64)) ::
                                                         (Etempvar _t'75 tushort) ::
                                                         (Eaddrof
                                                           (Evar _out tuint)
                                                           (tptr tuint)) ::
                                                         nil)))
                                                    (Sset __rc__7
                                                      (Etempvar _t'15 tint)))
                                                  (Sifthenelse (Ebinop One
                                                                 (Etempvar __rc__7 tint)
                                                                 (Econst_int (Int.repr 0) tint)
                                                                 tint)
                                                    (Sreturn (Some (Etempvar __rc__7 tint)))
                                                    Sskip))
                                                Sbreak)
                                              (Ssequence
                                                (Ssequence
                                                  (Sset _t'74
                                                    (Efield
                                                      (Ederef
                                                        (Etempvar _st (tptr (Tstruct __337 noattr)))
                                                        (Tstruct __337 noattr))
                                                      _n_pool_ty tuint))
                                                  (Sifthenelse (Ebinop Oge
                                                                 (Etempvar _t'74 tuint)
                                                                 (Econst_int (Int.repr 4194304) tint)
                                                                 tint)
                                                    (Sreturn (Some (Econst_int (Int.repr (-2)) tint)))
                                                    Sskip))
                                                (Ssequence
                                                  (Ssequence
                                                    (Sset _t'16
                                                      (Efield
                                                        (Ederef
                                                          (Etempvar _st (tptr (Tstruct __337 noattr)))
                                                          (Tstruct __337 noattr))
                                                        _n_pool_ty tuint))
                                                    (Sassign
                                                      (Efield
                                                        (Ederef
                                                          (Etempvar _st (tptr (Tstruct __337 noattr)))
                                                          (Tstruct __337 noattr))
                                                        _n_pool_ty tuint)
                                                      (Ebinop Oadd
                                                        (Etempvar _t'16 tuint)
                                                        (Econst_int (Int.repr 1) tint)
                                                        tuint)))
                                                  (Ssequence
                                                    (Sset _t'73
                                                      (Evar _out tuint))
                                                    (Sassign
                                                      (Ederef
                                                        (Ebinop Oadd
                                                          (Efield
                                                            (Ederef
                                                              (Etempvar _st (tptr (Tstruct __337 noattr)))
                                                              (Tstruct __337 noattr))
                                                            _pool_ty
                                                            (tarray tuint 4194304))
                                                          (Etempvar _t'16 tuint)
                                                          (tptr tuint))
                                                        tuint)
                                                      (Etempvar _t'73 tuint))))))
                                            (Ssequence
                                              (Sloop
                                                (Ssequence
                                                  (Ssequence
                                                    (Ssequence
                                                      (Sset _t'72
                                                        (Evar _n tushort))
                                                      (Scall (Some _t'17)
                                                        (Evar _hol_mk_tm 
                                                        (Tfunction
                                                          ((tptr (Tstruct __337 noattr)) ::
                                                           tuchar :: tuint ::
                                                           tuint ::
                                                           (tptr tuint) ::
                                                           tushort ::
                                                           (tptr tuint) ::
                                                           nil) tint
                                                          cc_default))
                                                        ((Etempvar _st (tptr (Tstruct __337 noattr))) ::
                                                         (Econst_int (Int.repr 18) tint) ::
                                                         (Etempvar _idx tuint) ::
                                                         (Econst_int (Int.repr 0) tuint) ::
                                                         (Evar _args (tarray tuint 64)) ::
                                                         (Etempvar _t'72 tushort) ::
                                                         (Eaddrof
                                                           (Evar _out tuint)
                                                           (tptr tuint)) ::
                                                         nil)))
                                                    (Sset __rc__8
                                                      (Etempvar _t'17 tint)))
                                                  (Sifthenelse (Ebinop One
                                                                 (Etempvar __rc__8 tint)
                                                                 (Econst_int (Int.repr 0) tint)
                                                                 tint)
                                                    (Sreturn (Some (Etempvar __rc__8 tint)))
                                                    Sskip))
                                                Sbreak)
                                              (Ssequence
                                                (Ssequence
                                                  (Sset _t'71
                                                    (Efield
                                                      (Ederef
                                                        (Etempvar _st (tptr (Tstruct __337 noattr)))
                                                        (Tstruct __337 noattr))
                                                      _n_pool_tm tuint))
                                                  (Sifthenelse (Ebinop Oge
                                                                 (Etempvar _t'71 tuint)
                                                                 (Econst_int (Int.repr 2097152) tint)
                                                                 tint)
                                                    (Sreturn (Some (Econst_int (Int.repr (-2)) tint)))
                                                    Sskip))
                                                (Ssequence
                                                  (Ssequence
                                                    (Sset _t'18
                                                      (Efield
                                                        (Ederef
                                                          (Etempvar _st (tptr (Tstruct __337 noattr)))
                                                          (Tstruct __337 noattr))
                                                        _n_pool_tm tuint))
                                                    (Sassign
                                                      (Efield
                                                        (Ederef
                                                          (Etempvar _st (tptr (Tstruct __337 noattr)))
                                                          (Tstruct __337 noattr))
                                                        _n_pool_tm tuint)
                                                      (Ebinop Oadd
                                                        (Etempvar _t'18 tuint)
                                                        (Econst_int (Int.repr 1) tint)
                                                        tuint)))
                                                  (Ssequence
                                                    (Sset _t'70
                                                      (Evar _out tuint))
                                                    (Sassign
                                                      (Ederef
                                                        (Ebinop Oadd
                                                          (Efield
                                                            (Ederef
                                                              (Etempvar _st (tptr (Tstruct __337 noattr)))
                                                              (Tstruct __337 noattr))
                                                            _pool_tm
                                                            (tarray tuint 2097152))
                                                          (Etempvar _t'18 tuint)
                                                          (tptr tuint))
                                                        tuint)
                                                      (Etempvar _t'70 tuint))))))))
                                        (Sset _last_op
                                          (Econst_int (Int.repr 0) tint)))))))))
                          (Ssequence
                            (Ssequence
                              (Sset _t'67 (Evar _tag tuchar))
                              (Sifthenelse (Ebinop Oge
                                             (Etempvar _t'67 tuchar)
                                             (Econst_int (Int.repr 16) tint)
                                             tint)
                                (Ssequence
                                  (Sset _t'68 (Evar _tag tuchar))
                                  (Sset _t'29
                                    (Ecast
                                      (Ebinop Ole (Etempvar _t'68 tuchar)
                                        (Econst_int (Int.repr 20) tint) tint)
                                      tbool)))
                                (Sset _t'29 (Econst_int (Int.repr 0) tint))))
                            (Sifthenelse (Etempvar _t'29 tint)
                              (Ssequence
                                (Sloop
                                  (Ssequence
                                    (Ssequence
                                      (Scall (Some _t'19)
                                        (Evar _rd_u32 (Tfunction
                                                        ((tptr tuchar) ::
                                                         tuint ::
                                                         (tptr tuint) ::
                                                         (tptr tuint) :: nil)
                                                        tint cc_default))
                                        ((Etempvar _b (tptr tuchar)) ::
                                         (Etempvar _l tuint) ::
                                         (Etempvar _p (tptr tuint)) ::
                                         (Eaddrof (Evar _a tuint)
                                           (tptr tuint)) :: nil))
                                      (Sset __rc__9 (Etempvar _t'19 tint)))
                                    (Sifthenelse (Ebinop One
                                                   (Etempvar __rc__9 tint)
                                                   (Econst_int (Int.repr 0) tint)
                                                   tint)
                                      (Sreturn (Some (Etempvar __rc__9 tint)))
                                      Sskip))
                                  Sbreak)
                                (Ssequence
                                  (Sloop
                                    (Ssequence
                                      (Ssequence
                                        (Scall (Some _t'20)
                                          (Evar _rd_u32 (Tfunction
                                                          ((tptr tuchar) ::
                                                           tuint ::
                                                           (tptr tuint) ::
                                                           (tptr tuint) ::
                                                           nil) tint
                                                          cc_default))
                                          ((Etempvar _b (tptr tuchar)) ::
                                           (Etempvar _l tuint) ::
                                           (Etempvar _p (tptr tuint)) ::
                                           (Eaddrof (Evar _c tuint)
                                             (tptr tuint)) :: nil))
                                        (Sset __rc__10 (Etempvar _t'20 tint)))
                                      (Sifthenelse (Ebinop One
                                                     (Etempvar __rc__10 tint)
                                                     (Econst_int (Int.repr 0) tint)
                                                     tint)
                                        (Sreturn (Some (Etempvar __rc__10 tint)))
                                        Sskip))
                                    Sbreak)
                                  (Ssequence
                                    (Ssequence
                                      (Ssequence
                                        (Sset _t'65 (Evar _tag tuchar))
                                        (Sifthenelse (Ebinop Oeq
                                                       (Etempvar _t'65 tuchar)
                                                       (Econst_int (Int.repr 16) tint)
                                                       tint)
                                          (Sset _t'23
                                            (Econst_int (Int.repr 1) tint))
                                          (Ssequence
                                            (Sset _t'66 (Evar _tag tuchar))
                                            (Sset _t'23
                                              (Ecast
                                                (Ebinop Oeq
                                                  (Etempvar _t'66 tuchar)
                                                  (Econst_int (Int.repr 17) tint)
                                                  tint) tbool)))))
                                      (Sifthenelse (Etempvar _t'23 tint)
                                        (Ssequence
                                          (Ssequence
                                            (Sset _t'63 (Evar _c tuint))
                                            (Ssequence
                                              (Sset _t'64
                                                (Efield
                                                  (Ederef
                                                    (Etempvar _st (tptr (Tstruct __337 noattr)))
                                                    (Tstruct __337 noattr))
                                                  _n_pool_ty tuint))
                                              (Sifthenelse (Ebinop Oge
                                                             (Etempvar _t'63 tuint)
                                                             (Etempvar _t'64 tuint)
                                                             tint)
                                                (Sreturn (Some (Econst_int (Int.repr (-1)) tint)))
                                                Sskip)))
                                          (Ssequence
                                            (Sset _t'61 (Evar _c tuint))
                                            (Ssequence
                                              (Sset _t'62
                                                (Ederef
                                                  (Ebinop Oadd
                                                    (Efield
                                                      (Ederef
                                                        (Etempvar _st (tptr (Tstruct __337 noattr)))
                                                        (Tstruct __337 noattr))
                                                      _pool_ty
                                                      (tarray tuint 4194304))
                                                    (Etempvar _t'61 tuint)
                                                    (tptr tuint)) tuint))
                                              (Sassign (Evar _c tuint)
                                                (Etempvar _t'62 tuint)))))
                                        (Ssequence
                                          (Sset _t'44 (Evar _tag tuchar))
                                          (Sifthenelse (Ebinop Oeq
                                                         (Etempvar _t'44 tuchar)
                                                         (Econst_int (Int.repr 19) tint)
                                                         tint)
                                            (Ssequence
                                              (Ssequence
                                                (Ssequence
                                                  (Sset _t'57
                                                    (Evar _a tuint))
                                                  (Ssequence
                                                    (Sset _t'58
                                                      (Efield
                                                        (Ederef
                                                          (Etempvar _st (tptr (Tstruct __337 noattr)))
                                                          (Tstruct __337 noattr))
                                                        _n_pool_tm tuint))
                                                    (Sifthenelse (Ebinop Oge
                                                                   (Etempvar _t'57 tuint)
                                                                   (Etempvar _t'58 tuint)
                                                                   tint)
                                                      (Sset _t'21
                                                        (Econst_int (Int.repr 1) tint))
                                                      (Ssequence
                                                        (Sset _t'59
                                                          (Evar _c tuint))
                                                        (Ssequence
                                                          (Sset _t'60
                                                            (Efield
                                                              (Ederef
                                                                (Etempvar _st (tptr (Tstruct __337 noattr)))
                                                                (Tstruct __337 noattr))
                                                              _n_pool_tm
                                                              tuint))
                                                          (Sset _t'21
                                                            (Ecast
                                                              (Ebinop Oge
                                                                (Etempvar _t'59 tuint)
                                                                (Etempvar _t'60 tuint)
                                                                tint) tbool)))))))
                                                (Sifthenelse (Etempvar _t'21 tint)
                                                  (Sreturn (Some (Econst_int (Int.repr (-1)) tint)))
                                                  Sskip))
                                              (Ssequence
                                                (Ssequence
                                                  (Sset _t'55
                                                    (Evar _a tuint))
                                                  (Ssequence
                                                    (Sset _t'56
                                                      (Ederef
                                                        (Ebinop Oadd
                                                          (Efield
                                                            (Ederef
                                                              (Etempvar _st (tptr (Tstruct __337 noattr)))
                                                              (Tstruct __337 noattr))
                                                            _pool_tm
                                                            (tarray tuint 2097152))
                                                          (Etempvar _t'55 tuint)
                                                          (tptr tuint))
                                                        tuint))
                                                    (Sassign (Evar _a tuint)
                                                      (Etempvar _t'56 tuint))))
                                                (Ssequence
                                                  (Sset _t'53
                                                    (Evar _c tuint))
                                                  (Ssequence
                                                    (Sset _t'54
                                                      (Ederef
                                                        (Ebinop Oadd
                                                          (Efield
                                                            (Ederef
                                                              (Etempvar _st (tptr (Tstruct __337 noattr)))
                                                              (Tstruct __337 noattr))
                                                            _pool_tm
                                                            (tarray tuint 2097152))
                                                          (Etempvar _t'53 tuint)
                                                          (tptr tuint))
                                                        tuint))
                                                    (Sassign (Evar _c tuint)
                                                      (Etempvar _t'54 tuint))))))
                                            (Ssequence
                                              (Ssequence
                                                (Ssequence
                                                  (Sset _t'49
                                                    (Evar _a tuint))
                                                  (Ssequence
                                                    (Sset _t'50
                                                      (Efield
                                                        (Ederef
                                                          (Etempvar _st (tptr (Tstruct __337 noattr)))
                                                          (Tstruct __337 noattr))
                                                        _n_pool_ty tuint))
                                                    (Sifthenelse (Ebinop Oge
                                                                   (Etempvar _t'49 tuint)
                                                                   (Etempvar _t'50 tuint)
                                                                   tint)
                                                      (Sset _t'22
                                                        (Econst_int (Int.repr 1) tint))
                                                      (Ssequence
                                                        (Sset _t'51
                                                          (Evar _c tuint))
                                                        (Ssequence
                                                          (Sset _t'52
                                                            (Efield
                                                              (Ederef
                                                                (Etempvar _st (tptr (Tstruct __337 noattr)))
                                                                (Tstruct __337 noattr))
                                                              _n_pool_tm
                                                              tuint))
                                                          (Sset _t'22
                                                            (Ecast
                                                              (Ebinop Oge
                                                                (Etempvar _t'51 tuint)
                                                                (Etempvar _t'52 tuint)
                                                                tint) tbool)))))))
                                                (Sifthenelse (Etempvar _t'22 tint)
                                                  (Sreturn (Some (Econst_int (Int.repr (-1)) tint)))
                                                  Sskip))
                                              (Ssequence
                                                (Ssequence
                                                  (Sset _t'47
                                                    (Evar _a tuint))
                                                  (Ssequence
                                                    (Sset _t'48
                                                      (Ederef
                                                        (Ebinop Oadd
                                                          (Efield
                                                            (Ederef
                                                              (Etempvar _st (tptr (Tstruct __337 noattr)))
                                                              (Tstruct __337 noattr))
                                                            _pool_ty
                                                            (tarray tuint 4194304))
                                                          (Etempvar _t'47 tuint)
                                                          (tptr tuint))
                                                        tuint))
                                                    (Sassign (Evar _a tuint)
                                                      (Etempvar _t'48 tuint))))
                                                (Ssequence
                                                  (Sset _t'45
                                                    (Evar _c tuint))
                                                  (Ssequence
                                                    (Sset _t'46
                                                      (Ederef
                                                        (Ebinop Oadd
                                                          (Efield
                                                            (Ederef
                                                              (Etempvar _st (tptr (Tstruct __337 noattr)))
                                                              (Tstruct __337 noattr))
                                                            _pool_tm
                                                            (tarray tuint 2097152))
                                                          (Etempvar _t'45 tuint)
                                                          (tptr tuint))
                                                        tuint))
                                                    (Sassign (Evar _c tuint)
                                                      (Etempvar _t'46 tuint))))))))))
                                    (Ssequence
                                      (Sloop
                                        (Ssequence
                                          (Ssequence
                                            (Ssequence
                                              (Sset _t'41 (Evar _tag tuchar))
                                              (Ssequence
                                                (Sset _t'42 (Evar _a tuint))
                                                (Ssequence
                                                  (Sset _t'43
                                                    (Evar _c tuint))
                                                  (Scall (Some _t'24)
                                                    (Evar _hol_mk_tm 
                                                    (Tfunction
                                                      ((tptr (Tstruct __337 noattr)) ::
                                                       tuchar :: tuint ::
                                                       tuint ::
                                                       (tptr tuint) ::
                                                       tushort ::
                                                       (tptr tuint) :: nil)
                                                      tint cc_default))
                                                    ((Etempvar _st (tptr (Tstruct __337 noattr))) ::
                                                     (Etempvar _t'41 tuchar) ::
                                                     (Etempvar _t'42 tuint) ::
                                                     (Etempvar _t'43 tuint) ::
                                                     (Ecast
                                                       (Econst_int (Int.repr 0) tint)
                                                       (tptr tvoid)) ::
                                                     (Econst_int (Int.repr 0) tuint) ::
                                                     (Eaddrof
                                                       (Evar _out tuint)
                                                       (tptr tuint)) :: nil)))))
                                            (Sset __rc__11
                                              (Etempvar _t'24 tint)))
                                          (Sifthenelse (Ebinop One
                                                         (Etempvar __rc__11 tint)
                                                         (Econst_int (Int.repr 0) tint)
                                                         tint)
                                            (Sreturn (Some (Etempvar __rc__11 tint)))
                                            Sskip))
                                        Sbreak)
                                      (Ssequence
                                        (Sset _t'39
                                          (Efield
                                            (Ederef
                                              (Etempvar _st (tptr (Tstruct __337 noattr)))
                                              (Tstruct __337 noattr))
                                            _n_pool_tm tuint))
                                        (Sifthenelse (Ebinop Oge
                                                       (Etempvar _t'39 tuint)
                                                       (Econst_int (Int.repr 2097152) tint)
                                                       tint)
                                          (Sreturn (Some (Econst_int (Int.repr (-2)) tint)))
                                          (Ssequence
                                            (Ssequence
                                              (Ssequence
                                                (Sset _t'25
                                                  (Efield
                                                    (Ederef
                                                      (Etempvar _st (tptr (Tstruct __337 noattr)))
                                                      (Tstruct __337 noattr))
                                                    _n_pool_tm tuint))
                                                (Sassign
                                                  (Efield
                                                    (Ederef
                                                      (Etempvar _st (tptr (Tstruct __337 noattr)))
                                                      (Tstruct __337 noattr))
                                                    _n_pool_tm tuint)
                                                  (Ebinop Oadd
                                                    (Etempvar _t'25 tuint)
                                                    (Econst_int (Int.repr 1) tint)
                                                    tuint)))
                                              (Ssequence
                                                (Sset _t'40
                                                  (Evar _out tuint))
                                                (Sassign
                                                  (Ederef
                                                    (Ebinop Oadd
                                                      (Efield
                                                        (Ederef
                                                          (Etempvar _st (tptr (Tstruct __337 noattr)))
                                                          (Tstruct __337 noattr))
                                                        _pool_tm
                                                        (tarray tuint 2097152))
                                                      (Etempvar _t'25 tuint)
                                                      (tptr tuint)) tuint)
                                                  (Etempvar _t'40 tuint))))
                                            (Sset _last_op
                                              (Econst_int (Int.repr 0) tint)))))))))
                              (Ssequence
                                (Ssequence
                                  (Sifthenelse (Etempvar _allow_ops tint)
                                    (Ssequence
                                      (Sset _t'38 (Evar _tag tuchar))
                                      (Sset _t'27
                                        (Ecast
                                          (Ebinop Oge (Etempvar _t'38 tuchar)
                                            (Econst_int (Int.repr 32) tuint)
                                            tint) tbool)))
                                    (Sset _t'27
                                      (Econst_int (Int.repr 0) tint)))
                                  (Sifthenelse (Etempvar _t'27 tint)
                                    (Ssequence
                                      (Sset _t'37 (Evar _tag tuchar))
                                      (Sset _t'28
                                        (Ecast
                                          (Ebinop Ole (Etempvar _t'37 tuchar)
                                            (Econst_int (Int.repr 45) tuint)
                                            tint) tbool)))
                                    (Sset _t'28
                                      (Econst_int (Int.repr 0) tint))))
                                (Sifthenelse (Etempvar _t'28 tint)
                                  (Ssequence
                                    (Ssequence
                                      (Sset _t'35
                                        (Efield
                                          (Ederef
                                            (Etempvar _st (tptr (Tstruct __337 noattr)))
                                            (Tstruct __337 noattr)) _n_steps
                                          tuint))
                                      (Sifthenelse (Ebinop Oge
                                                     (Etempvar _t'35 tuint)
                                                     (Econst_int (Int.repr 262144) tint)
                                                     tint)
                                        (Sreturn (Some (Econst_int (Int.repr (-2)) tint)))
                                        (Sloop
                                          (Ssequence
                                            (Ssequence
                                              (Ssequence
                                                (Sset _t'36
                                                  (Evar _tag tuchar))
                                                (Scall (Some _t'26)
                                                  (Evar _hol_exec_op 
                                                  (Tfunction
                                                    ((tptr (Tstruct __337 noattr)) ::
                                                     tuchar ::
                                                     (tptr tuchar) ::
                                                     tuint :: (tptr tuint) ::
                                                     nil) tint cc_default))
                                                  ((Etempvar _st (tptr (Tstruct __337 noattr))) ::
                                                   (Ecast
                                                     (Ebinop Osub
                                                       (Etempvar _t'36 tuchar)
                                                       (Econst_int (Int.repr 32) tuint)
                                                       tuint) tuchar) ::
                                                   (Etempvar _b (tptr tuchar)) ::
                                                   (Etempvar _l tuint) ::
                                                   (Etempvar _p (tptr tuint)) ::
                                                   nil)))
                                              (Sset __rc__12
                                                (Etempvar _t'26 tint)))
                                            (Sifthenelse (Ebinop One
                                                           (Etempvar __rc__12 tint)
                                                           (Econst_int (Int.repr 0) tint)
                                                           tint)
                                              (Sreturn (Some (Etempvar __rc__12 tint)))
                                              Sskip))
                                          Sbreak)))
                                    (Sset _last_op
                                      (Econst_int (Int.repr 1) tint)))
                                  (Sreturn (Some (Econst_int (Int.repr (-1)) tint)))))))))))))
              (Sset _i
                (Ebinop Oadd (Etempvar _i tuint)
                  (Econst_int (Int.repr 1) tint) tuint))))
          (Ssequence
            (Ssequence
              (Sifthenelse (Etempvar _allow_ops tint)
                (Ssequence
                  (Sset _t'33
                    (Efield
                      (Ederef (Etempvar _st (tptr (Tstruct __337 noattr)))
                        (Tstruct __337 noattr)) _n_steps tuint))
                  (Sifthenelse (Ebinop Oeq (Etempvar _t'33 tuint)
                                 (Econst_int (Int.repr 0) tuint) tint)
                    (Sset _t'31 (Ecast (Econst_int (Int.repr 1) tint) tbool))
                    (Ssequence
                      (Sset _t'31
                        (Ecast (Eunop Onotbool (Etempvar _last_op tint) tint)
                          tbool))
                      (Sset _t'31 (Ecast (Etempvar _t'31 tint) tbool)))))
                (Sset _t'31 (Econst_int (Int.repr 0) tint)))
              (Sifthenelse (Etempvar _t'31 tint)
                (Sset _t'32 (Ecast (Econst_int (Int.repr (-1)) tint) tint))
                (Sset _t'32 (Ecast (Econst_int (Int.repr 0) tint) tint))))
            (Sreturn (Some (Etempvar _t'32 tint)))))))))
|}.

Definition f_decode_tail := {|
  fn_return := tint;
  fn_callconv := cc_default;
  fn_params := ((_st, (tptr (Tstruct __337 noattr))) ::
                (_b, (tptr tuchar)) :: (_l, tuint) :: (_p, (tptr tuint)) ::
                (_fuel, (tptr tulong)) :: (_nu, (tptr tuint)) ::
                (_cl, (tptr tuint)) :: (_cert, (tptr (tptr tuchar))) ::
                (_clen, (tptr tuint)) :: nil);
  fn_vars := ((_cidx, tuint) :: nil);
  fn_temps := ((_i, tuint) :: (__rc, tint) :: (__rc__1, tint) ::
               (__rc__2, tint) :: (__rc__3, tint) :: (__rc__4, tint) ::
               (_t'6, tint) :: (_t'5, tint) :: (_t'4, tint) ::
               (_t'3, tint) :: (_t'2, tint) :: (_t'1, tint) ::
               (_t'19, tuint) :: (_t'18, tuint) :: (_t'17, tuint) ::
               (_t'16, tuint) :: (_t'15, tuint) :: (_t'14, tuint) ::
               (_t'13, tuint) :: (_t'12, tuint) :: (_t'11, tuint) ::
               (_t'10, tuint) :: (_t'9, tuint) :: (_t'8, tuint) ::
               (_t'7, tuint) :: nil);
  fn_body :=
(Ssequence
  (Sloop
    (Ssequence
      (Ssequence
        (Scall (Some _t'1)
          (Evar _rd_u64 (Tfunction
                          ((tptr tuchar) :: tuint :: (tptr tuint) ::
                           (tptr tulong) :: nil) tint cc_default))
          ((Etempvar _b (tptr tuchar)) :: (Etempvar _l tuint) ::
           (Etempvar _p (tptr tuint)) :: (Etempvar _fuel (tptr tulong)) ::
           nil))
        (Sset __rc (Etempvar _t'1 tint)))
      (Sifthenelse (Ebinop One (Etempvar __rc tint)
                     (Econst_int (Int.repr 0) tint) tint)
        (Sreturn (Some (Etempvar __rc tint)))
        Sskip))
    Sbreak)
  (Ssequence
    (Sloop
      (Ssequence
        (Ssequence
          (Scall (Some _t'2)
            (Evar _rd_u32 (Tfunction
                            ((tptr tuchar) :: tuint :: (tptr tuint) ::
                             (tptr tuint) :: nil) tint cc_default))
            ((Etempvar _b (tptr tuchar)) :: (Etempvar _l tuint) ::
             (Etempvar _p (tptr tuint)) :: (Etempvar _nu (tptr tuint)) ::
             nil))
          (Sset __rc__1 (Etempvar _t'2 tint)))
        (Sifthenelse (Ebinop One (Etempvar __rc__1 tint)
                       (Econst_int (Int.repr 0) tint) tint)
          (Sreturn (Some (Etempvar __rc__1 tint)))
          Sskip))
      Sbreak)
    (Ssequence
      (Ssequence
        (Sset _t'17 (Ederef (Etempvar _nu (tptr tuint)) tuint))
        (Sifthenelse (Ebinop Ogt (Etempvar _t'17 tuint)
                       (Econst_int (Int.repr 256) tint) tint)
          (Sreturn (Some (Econst_int (Int.repr (-2)) tint)))
          (Ssequence
            (Sset _t'18 (Ederef (Etempvar _p (tptr tuint)) tuint))
            (Ssequence
              (Sset _t'19 (Ederef (Etempvar _nu (tptr tuint)) tuint))
              (Sifthenelse (Ebinop Olt
                             (Ebinop Osub (Etempvar _l tuint)
                               (Etempvar _t'18 tuint) tuint)
                             (Ebinop Omul (Etempvar _t'19 tuint)
                               (Econst_int (Int.repr 128) tuint) tuint) tint)
                (Sreturn (Some (Econst_int (Int.repr (-1)) tint)))
                Sskip)))))
      (Ssequence
        (Ssequence
          (Sset _i (Econst_int (Int.repr 0) tuint))
          (Sloop
            (Ssequence
              (Ssequence
                (Sset _t'16 (Ederef (Etempvar _nu (tptr tuint)) tuint))
                (Sifthenelse (Ebinop Olt (Etempvar _i tuint)
                               (Etempvar _t'16 tuint) tint)
                  Sskip
                  Sbreak))
              (Ssequence
                (Ssequence
                  (Sset _t'15 (Ederef (Etempvar _p (tptr tuint)) tuint))
                  (Scall None
                    (Evar _memcpy (Tfunction
                                    ((tptr tvoid) :: (tptr tvoid) ::
                                     tulong :: nil) (tptr tvoid) cc_default))
                    ((Efield
                       (Ederef
                         (Ebinop Oadd
                           (Efield
                             (Ederef
                               (Etempvar _st (tptr (Tstruct __337 noattr)))
                               (Tstruct __337 noattr)) _used_scratch
                             (tarray (Tstruct __189 noattr) 256))
                           (Etempvar _i tuint) (tptr (Tstruct __189 noattr)))
                         (Tstruct __189 noattr)) _b (tarray tuchar 128)) ::
                     (Ebinop Oadd (Etempvar _b (tptr tuchar))
                       (Etempvar _t'15 tuint) (tptr tuchar)) ::
                     (Econst_int (Int.repr 128) tuint) :: nil)))
                (Ssequence
                  (Sset _t'14 (Ederef (Etempvar _p (tptr tuint)) tuint))
                  (Sassign (Ederef (Etempvar _p (tptr tuint)) tuint)
                    (Ebinop Oadd (Etempvar _t'14 tuint)
                      (Econst_int (Int.repr 128) tuint) tuint)))))
            (Sset _i
              (Ebinop Oadd (Etempvar _i tuint) (Econst_int (Int.repr 1) tint)
                tuint))))
        (Ssequence
          (Sloop
            (Ssequence
              (Ssequence
                (Scall (Some _t'3)
                  (Evar _decode_records (Tfunction
                                          ((tptr (Tstruct __337 noattr)) ::
                                           (tptr tuchar) :: tuint ::
                                           (tptr tuint) :: tint :: nil) tint
                                          cc_default))
                  ((Etempvar _st (tptr (Tstruct __337 noattr))) ::
                   (Etempvar _b (tptr tuchar)) :: (Etempvar _l tuint) ::
                   (Etempvar _p (tptr tuint)) ::
                   (Econst_int (Int.repr 0) tint) :: nil))
                (Sset __rc__2 (Etempvar _t'3 tint)))
              (Sifthenelse (Ebinop One (Etempvar __rc__2 tint)
                             (Econst_int (Int.repr 0) tint) tint)
                (Sreturn (Some (Etempvar __rc__2 tint)))
                Sskip))
            Sbreak)
          (Ssequence
            (Sloop
              (Ssequence
                (Ssequence
                  (Scall (Some _t'4)
                    (Evar _rd_u32 (Tfunction
                                    ((tptr tuchar) :: tuint ::
                                     (tptr tuint) :: (tptr tuint) :: nil)
                                    tint cc_default))
                    ((Etempvar _b (tptr tuchar)) :: (Etempvar _l tuint) ::
                     (Etempvar _p (tptr tuint)) ::
                     (Eaddrof (Evar _cidx tuint) (tptr tuint)) :: nil))
                  (Sset __rc__3 (Etempvar _t'4 tint)))
                (Sifthenelse (Ebinop One (Etempvar __rc__3 tint)
                               (Econst_int (Int.repr 0) tint) tint)
                  (Sreturn (Some (Etempvar __rc__3 tint)))
                  Sskip))
              Sbreak)
            (Ssequence
              (Sloop
                (Ssequence
                  (Ssequence
                    (Scall (Some _t'5)
                      (Evar _rd_u32 (Tfunction
                                      ((tptr tuchar) :: tuint ::
                                       (tptr tuint) :: (tptr tuint) :: nil)
                                      tint cc_default))
                      ((Etempvar _b (tptr tuchar)) :: (Etempvar _l tuint) ::
                       (Etempvar _p (tptr tuint)) ::
                       (Etempvar _clen (tptr tuint)) :: nil))
                    (Sset __rc__4 (Etempvar _t'5 tint)))
                  (Sifthenelse (Ebinop One (Etempvar __rc__4 tint)
                                 (Econst_int (Int.repr 0) tint) tint)
                    (Sreturn (Some (Etempvar __rc__4 tint)))
                    Sskip))
                Sbreak)
              (Ssequence
                (Ssequence
                  (Sset _t'10 (Evar _cidx tuint))
                  (Ssequence
                    (Sset _t'11
                      (Efield
                        (Ederef (Etempvar _st (tptr (Tstruct __337 noattr)))
                          (Tstruct __337 noattr)) _n_pool_tm tuint))
                    (Sifthenelse (Ebinop Oge (Etempvar _t'10 tuint)
                                   (Etempvar _t'11 tuint) tint)
                      (Sset _t'6 (Econst_int (Int.repr 1) tint))
                      (Ssequence
                        (Sset _t'12
                          (Ederef (Etempvar _p (tptr tuint)) tuint))
                        (Ssequence
                          (Sset _t'13
                            (Ederef (Etempvar _clen (tptr tuint)) tuint))
                          (Sset _t'6
                            (Ecast
                              (Ebinop One
                                (Ebinop Osub (Etempvar _l tuint)
                                  (Etempvar _t'12 tuint) tuint)
                                (Etempvar _t'13 tuint) tint) tbool)))))))
                (Sifthenelse (Etempvar _t'6 tint)
                  (Sreturn (Some (Econst_int (Int.repr (-1)) tint)))
                  (Ssequence
                    (Ssequence
                      (Sset _t'8 (Evar _cidx tuint))
                      (Ssequence
                        (Sset _t'9
                          (Ederef
                            (Ebinop Oadd
                              (Efield
                                (Ederef
                                  (Etempvar _st (tptr (Tstruct __337 noattr)))
                                  (Tstruct __337 noattr)) _pool_tm
                                (tarray tuint 2097152)) (Etempvar _t'8 tuint)
                              (tptr tuint)) tuint))
                        (Sassign (Ederef (Etempvar _cl (tptr tuint)) tuint)
                          (Etempvar _t'9 tuint))))
                    (Ssequence
                      (Ssequence
                        (Sset _t'7 (Ederef (Etempvar _p (tptr tuint)) tuint))
                        (Sassign
                          (Ederef (Etempvar _cert (tptr (tptr tuchar)))
                            (tptr tuchar))
                          (Ebinop Oadd (Etempvar _b (tptr tuchar))
                            (Etempvar _t'7 tuint) (tptr tuchar))))
                      (Sreturn (Some (Econst_int (Int.repr 0) tint))))))))))))))
|}.

Definition f_apply_kind := {|
  fn_return := tint;
  fn_callconv := cc_default;
  fn_params := ((_st, (tptr (Tstruct __337 noattr))) :: (_kind, tuint) ::
                (_blob, (tptr tuchar)) :: (_len, tuint) ::
                (_out, (tptr (Tstruct __189 noattr))) :: nil);
  fn_vars := ((_pos, tuint) :: (_nu, tuint) :: (_cl, tuint) ::
              (_clen, tuint) :: (_fuel, tulong) :: (_cert, (tptr tuchar)) ::
              (_ni, tuint) :: (_sthm, (Tstruct __189 noattr)) ::
              (_ch, (Tstruct __189 noattr)) :: nil);
  fn_temps := ((_last, (tptr (Tstruct __319 noattr))) :: (__rc, tint) ::
               (__rc__1, tint) :: (_code, (tptr tuchar)) ::
               (__rc__2, tint) :: (__rc__3, tint) :: (__rc__4, tint) ::
               (__rc__5, tint) :: (__rc__6, tint) :: (_t'10, tint) ::
               (_t'9, tint) :: (_t'8, tint) :: (_t'7, tint) ::
               (_t'6, tint) :: (_t'5, tint) :: (_t'4, tint) ::
               (_t'3, tint) :: (_t'2, tint) :: (_t'1, tint) ::
               (_t'39, tuint) :: (_t'38, tuint) :: (_t'37, tuint) ::
               (_t'36, tuint) :: (_t'35, tuint) :: (_t'34, tuint) ::
               (_t'33, tuint) :: (_t'32, tuint) :: (_t'31, tuint) ::
               (_t'30, tuint) :: (_t'29, tuint) :: (_t'28, tuint) ::
               (_t'27, tuint) :: (_t'26, tuint) :: (_t'25, tuint) ::
               (_t'24, tuint) :: (_t'23, (tptr tuchar)) :: (_t'22, tuint) ::
               (_t'21, tuint) :: (_t'20, tulong) :: (_t'19, tuint) ::
               (_t'18, tuint) :: (_t'17, tuint) :: (_t'16, tuint) ::
               (_t'15, tuint) :: (_t'14, (tptr tuchar)) :: (_t'13, tuint) ::
               (_t'12, tuint) :: (_t'11, tulong) :: nil);
  fn_body :=
(Ssequence
  (Sassign (Evar _pos tuint) (Econst_int (Int.repr 0) tuint))
  (Ssequence
    (Sassign (Evar _nu tuint) (Econst_int (Int.repr 0) tuint))
    (Ssequence
      (Sassign (Evar _cl tuint) (Econst_int (Int.repr 0) tuint))
      (Ssequence
        (Sassign (Evar _clen tuint) (Econst_int (Int.repr 0) tuint))
        (Ssequence
          (Sassign (Evar _fuel tulong) (Econst_int (Int.repr 0) tuint))
          (Ssequence
            (Sassign (Evar _cert (tptr tuchar))
              (Ecast (Econst_int (Int.repr 0) tint) (tptr tvoid)))
            (Ssequence
              (Sifthenelse (Ebinop Oeq (Etempvar _kind tuint)
                             (Econst_int (Int.repr 1) tuint) tint)
                (Ssequence
                  (Sloop
                    (Ssequence
                      (Ssequence
                        (Scall (Some _t'1)
                          (Evar _check_hdr (Tfunction
                                             ((tptr tuchar) :: tuint ::
                                              (tptr tuint) ::
                                              (tptr tschar) :: nil) tint
                                             cc_default))
                          ((Etempvar _blob (tptr tuchar)) ::
                           (Etempvar _len tuint) ::
                           (Eaddrof (Evar _pos tuint) (tptr tuint)) ::
                           (Evar ___stringlit_4 (tarray tschar 5)) :: nil))
                        (Sset __rc (Etempvar _t'1 tint)))
                      (Sifthenelse (Ebinop One (Etempvar __rc tint)
                                     (Econst_int (Int.repr 0) tint) tint)
                        (Sreturn (Some (Etempvar __rc tint)))
                        Sskip))
                    Sbreak)
                  (Ssequence
                    (Sloop
                      (Ssequence
                        (Ssequence
                          (Scall (Some _t'2)
                            (Evar _decode_records (Tfunction
                                                    ((tptr (Tstruct __337 noattr)) ::
                                                     (tptr tuchar) ::
                                                     tuint :: (tptr tuint) ::
                                                     tint :: nil) tint
                                                    cc_default))
                            ((Etempvar _st (tptr (Tstruct __337 noattr))) ::
                             (Etempvar _blob (tptr tuchar)) ::
                             (Etempvar _len tuint) ::
                             (Eaddrof (Evar _pos tuint) (tptr tuint)) ::
                             (Econst_int (Int.repr 1) tint) :: nil))
                          (Sset __rc__1 (Etempvar _t'2 tint)))
                        (Sifthenelse (Ebinop One (Etempvar __rc__1 tint)
                                       (Econst_int (Int.repr 0) tint) tint)
                          (Sreturn (Some (Etempvar __rc__1 tint)))
                          Sskip))
                      Sbreak)
                    (Ssequence
                      (Ssequence
                        (Sset _t'38 (Evar _pos tuint))
                        (Sifthenelse (Ebinop One (Etempvar _t'38 tuint)
                                       (Etempvar _len tuint) tint)
                          (Sreturn (Some (Econst_int (Int.repr (-1)) tint)))
                          (Ssequence
                            (Sset _t'39
                              (Efield
                                (Ederef
                                  (Etempvar _st (tptr (Tstruct __337 noattr)))
                                  (Tstruct __337 noattr)) _n_steps tuint))
                            (Sset _last
                              (Ebinop Oadd
                                (Efield
                                  (Ederef
                                    (Etempvar _st (tptr (Tstruct __337 noattr)))
                                    (Tstruct __337 noattr)) _steps
                                  (tarray (Tstruct __319 noattr) 262144))
                                (Ebinop Osub (Etempvar _t'39 tuint)
                                  (Econst_int (Int.repr 1) tuint) tuint)
                                (tptr (Tstruct __319 noattr)))))))
                      (Ssequence
                        (Ssequence
                          (Sset _t'36
                            (Efield
                              (Ederef
                                (Etempvar _last (tptr (Tstruct __319 noattr)))
                                (Tstruct __319 noattr)) _hyp_len tuint))
                          (Sifthenelse (Ebinop One (Etempvar _t'36 tuint)
                                         (Econst_int (Int.repr 0) tuint)
                                         tint)
                            (Sreturn (Some (Econst_int (Int.repr (-6)) tint)))
                            (Ssequence
                              (Sset _t'37
                                (Efield
                                  (Ederef
                                    (Etempvar _last (tptr (Tstruct __319 noattr)))
                                    (Tstruct __319 noattr)) _axioms tuint))
                              (Sifthenelse (Ebinop One
                                             (Ebinop Oand
                                               (Etempvar _t'37 tuint)
                                               (Eunop Onotint
                                                 (Econst_int (Int.repr 7) tint)
                                                 tint) tuint)
                                             (Econst_int (Int.repr 0) tuint)
                                             tint)
                                (Sreturn (Some (Econst_int (Int.repr (-7)) tint)))
                                Sskip))))
                        (Ssequence
                          (Ssequence
                            (Sset _t'34
                              (Efield
                                (Ederef
                                  (Etempvar _last (tptr (Tstruct __319 noattr)))
                                  (Tstruct __319 noattr)) _concl tuint))
                            (Ssequence
                              (Sset _t'35
                                (Efield
                                  (Ederef
                                    (Etempvar _last (tptr (Tstruct __319 noattr)))
                                    (Tstruct __319 noattr)) _axioms tuint))
                              (Scall (Some _t'3)
                                (Evar _hol_insert_thm (Tfunction
                                                        ((tptr (Tstruct __337 noattr)) ::
                                                         tuint :: tuint ::
                                                         (tptr (Tstruct __189 noattr)) ::
                                                         (tptr tuint) :: nil)
                                                        tint cc_default))
                                ((Etempvar _st (tptr (Tstruct __337 noattr))) ::
                                 (Etempvar _t'34 tuint) ::
                                 (Etempvar _t'35 tuint) ::
                                 (Etempvar _out (tptr (Tstruct __189 noattr))) ::
                                 (Ecast (Econst_int (Int.repr 0) tint)
                                   (tptr tvoid)) :: nil))))
                          (Sreturn (Some (Etempvar _t'3 tint))))))))
                (Sifthenelse (Ebinop Oeq (Etempvar _kind tuint)
                               (Econst_int (Int.repr 2) tuint) tint)
                  (Ssequence
                    (Sloop
                      (Ssequence
                        (Ssequence
                          (Scall (Some _t'4)
                            (Evar _check_hdr (Tfunction
                                               ((tptr tuchar) :: tuint ::
                                                (tptr tuint) ::
                                                (tptr tschar) :: nil) tint
                                               cc_default))
                            ((Etempvar _blob (tptr tuchar)) ::
                             (Etempvar _len tuint) ::
                             (Eaddrof (Evar _pos tuint) (tptr tuint)) ::
                             (Evar ___stringlit_3 (tarray tschar 5)) :: nil))
                          (Sset __rc__2 (Etempvar _t'4 tint)))
                        (Sifthenelse (Ebinop One (Etempvar __rc__2 tint)
                                       (Econst_int (Int.repr 0) tint) tint)
                          (Sreturn (Some (Etempvar __rc__2 tint)))
                          Sskip))
                      Sbreak)
                    (Ssequence
                      (Sloop
                        (Ssequence
                          (Ssequence
                            (Scall (Some _t'5)
                              (Evar _rd_u32 (Tfunction
                                              ((tptr tuchar) :: tuint ::
                                               (tptr tuint) ::
                                               (tptr tuint) :: nil) tint
                                              cc_default))
                              ((Etempvar _blob (tptr tuchar)) ::
                               (Etempvar _len tuint) ::
                               (Eaddrof (Evar _pos tuint) (tptr tuint)) ::
                               (Eaddrof (Evar _ni tuint) (tptr tuint)) ::
                               nil))
                            (Sset __rc__3 (Etempvar _t'5 tint)))
                          (Sifthenelse (Ebinop One (Etempvar __rc__3 tint)
                                         (Econst_int (Int.repr 0) tint) tint)
                            (Sreturn (Some (Etempvar __rc__3 tint)))
                            Sskip))
                        Sbreak)
                      (Ssequence
                        (Ssequence
                          (Sset _t'30 (Evar _ni tuint))
                          (Sifthenelse (Ebinop Oeq (Etempvar _t'30 tuint)
                                         (Econst_int (Int.repr 0) tuint)
                                         tint)
                            (Sreturn (Some (Econst_int (Int.repr (-1)) tint)))
                            (Ssequence
                              (Sset _t'31 (Evar _ni tuint))
                              (Sifthenelse (Ebinop Ogt (Etempvar _t'31 tuint)
                                             (Econst_int (Int.repr 65536) tint)
                                             tint)
                                (Sreturn (Some (Econst_int (Int.repr (-2)) tint)))
                                (Ssequence
                                  (Sset _t'32 (Evar _pos tuint))
                                  (Ssequence
                                    (Sset _t'33 (Evar _ni tuint))
                                    (Sifthenelse (Ebinop Olt
                                                   (Ebinop Osub
                                                     (Etempvar _len tuint)
                                                     (Etempvar _t'32 tuint)
                                                     tuint)
                                                   (Ebinop Oadd
                                                     (Ebinop Omul
                                                       (Etempvar _t'33 tuint)
                                                       (Econst_int (Int.repr 4) tuint)
                                                       tuint)
                                                     (Econst_int (Int.repr 128) tuint)
                                                     tuint) tint)
                                      (Sreturn (Some (Econst_int (Int.repr (-1)) tint)))
                                      Sskip)))))))
                        (Ssequence
                          (Ssequence
                            (Sset _t'29 (Evar _pos tuint))
                            (Sset _code
                              (Ebinop Oadd (Etempvar _blob (tptr tuchar))
                                (Etempvar _t'29 tuint) (tptr tuchar))))
                          (Ssequence
                            (Ssequence
                              (Sset _t'27 (Evar _pos tuint))
                              (Ssequence
                                (Sset _t'28 (Evar _ni tuint))
                                (Sassign (Evar _pos tuint)
                                  (Ebinop Oadd (Etempvar _t'27 tuint)
                                    (Ebinop Omul (Etempvar _t'28 tuint)
                                      (Econst_int (Int.repr 4) tuint) tuint)
                                    tuint))))
                            (Ssequence
                              (Ssequence
                                (Sset _t'26 (Evar _pos tuint))
                                (Scall None
                                  (Evar _memcpy (Tfunction
                                                  ((tptr tvoid) ::
                                                   (tptr tvoid) :: tulong ::
                                                   nil) (tptr tvoid)
                                                  cc_default))
                                  ((Efield
                                     (Evar _sthm (Tstruct __189 noattr)) _b
                                     (tarray tuchar 128)) ::
                                   (Ebinop Oadd
                                     (Etempvar _blob (tptr tuchar))
                                     (Etempvar _t'26 tuint) (tptr tuchar)) ::
                                   (Econst_int (Int.repr 128) tuint) :: nil)))
                              (Ssequence
                                (Ssequence
                                  (Sset _t'25 (Evar _pos tuint))
                                  (Sassign (Evar _pos tuint)
                                    (Ebinop Oadd (Etempvar _t'25 tuint)
                                      (Econst_int (Int.repr 128) tuint)
                                      tuint)))
                                (Ssequence
                                  (Sloop
                                    (Ssequence
                                      (Ssequence
                                        (Scall (Some _t'6)
                                          (Evar _decode_tail (Tfunction
                                                               ((tptr (Tstruct __337 noattr)) ::
                                                                (tptr tuchar) ::
                                                                tuint ::
                                                                (tptr tuint) ::
                                                                (tptr tulong) ::
                                                                (tptr tuint) ::
                                                                (tptr tuint) ::
                                                                (tptr (tptr tuchar)) ::
                                                                (tptr tuint) ::
                                                                nil) tint
                                                               cc_default))
                                          ((Etempvar _st (tptr (Tstruct __337 noattr))) ::
                                           (Etempvar _blob (tptr tuchar)) ::
                                           (Etempvar _len tuint) ::
                                           (Eaddrof (Evar _pos tuint)
                                             (tptr tuint)) ::
                                           (Eaddrof (Evar _fuel tulong)
                                             (tptr tulong)) ::
                                           (Eaddrof (Evar _nu tuint)
                                             (tptr tuint)) ::
                                           (Eaddrof (Evar _cl tuint)
                                             (tptr tuint)) ::
                                           (Eaddrof
                                             (Evar _cert (tptr tuchar))
                                             (tptr (tptr tuchar))) ::
                                           (Eaddrof (Evar _clen tuint)
                                             (tptr tuint)) :: nil))
                                        (Sset __rc__4 (Etempvar _t'6 tint)))
                                      (Sifthenelse (Ebinop One
                                                     (Etempvar __rc__4 tint)
                                                     (Econst_int (Int.repr 0) tint)
                                                     tint)
                                        (Sreturn (Some (Etempvar __rc__4 tint)))
                                        Sskip))
                                    Sbreak)
                                  (Ssequence
                                    (Ssequence
                                      (Sset _t'19 (Evar _ni tuint))
                                      (Ssequence
                                        (Sset _t'20 (Evar _fuel tulong))
                                        (Ssequence
                                          (Sset _t'21 (Evar _nu tuint))
                                          (Ssequence
                                            (Sset _t'22 (Evar _cl tuint))
                                            (Ssequence
                                              (Sset _t'23
                                                (Evar _cert (tptr tuchar)))
                                              (Ssequence
                                                (Sset _t'24
                                                  (Evar _clen tuint))
                                                (Scall (Some _t'7)
                                                  (Evar _hol_reg_chk_body 
                                                  (Tfunction
                                                    ((tptr (Tstruct __337 noattr)) ::
                                                     (tptr tuchar) ::
                                                     tuint ::
                                                     (tptr (Tstruct __189 noattr)) ::
                                                     tulong ::
                                                     (tptr (Tstruct __189 noattr)) ::
                                                     tuint :: tuint ::
                                                     (tptr tuchar) ::
                                                     tuint ::
                                                     (tptr (Tstruct __189 noattr)) ::
                                                     nil) tint cc_default))
                                                  ((Etempvar _st (tptr (Tstruct __337 noattr))) ::
                                                   (Etempvar _code (tptr tuchar)) ::
                                                   (Etempvar _t'19 tuint) ::
                                                   (Eaddrof
                                                     (Evar _sthm (Tstruct __189 noattr))
                                                     (tptr (Tstruct __189 noattr))) ::
                                                   (Etempvar _t'20 tulong) ::
                                                   (Efield
                                                     (Ederef
                                                       (Etempvar _st (tptr (Tstruct __337 noattr)))
                                                       (Tstruct __337 noattr))
                                                     _used_scratch
                                                     (tarray (Tstruct __189 noattr) 256)) ::
                                                   (Etempvar _t'21 tuint) ::
                                                   (Etempvar _t'22 tuint) ::
                                                   (Etempvar _t'23 (tptr tuchar)) ::
                                                   (Etempvar _t'24 tuint) ::
                                                   (Etempvar _out (tptr (Tstruct __189 noattr))) ::
                                                   nil))))))))
                                    (Sreturn (Some (Etempvar _t'7 tint))))))))))))
                  (Sifthenelse (Ebinop Oeq (Etempvar _kind tuint)
                                 (Econst_int (Int.repr 3) tuint) tint)
                    (Ssequence
                      (Sloop
                        (Ssequence
                          (Ssequence
                            (Scall (Some _t'8)
                              (Evar _check_hdr (Tfunction
                                                 ((tptr tuchar) :: tuint ::
                                                  (tptr tuint) ::
                                                  (tptr tschar) :: nil) tint
                                                 cc_default))
                              ((Etempvar _blob (tptr tuchar)) ::
                               (Etempvar _len tuint) ::
                               (Eaddrof (Evar _pos tuint) (tptr tuint)) ::
                               (Evar ___stringlit_2 (tarray tschar 5)) ::
                               nil))
                            (Sset __rc__5 (Etempvar _t'8 tint)))
                          (Sifthenelse (Ebinop One (Etempvar __rc__5 tint)
                                         (Econst_int (Int.repr 0) tint) tint)
                            (Sreturn (Some (Etempvar __rc__5 tint)))
                            Sskip))
                        Sbreak)
                      (Ssequence
                        (Ssequence
                          (Sset _t'18 (Evar _pos tuint))
                          (Sifthenelse (Ebinop Olt
                                         (Ebinop Osub (Etempvar _len tuint)
                                           (Etempvar _t'18 tuint) tuint)
                                         (Econst_int (Int.repr 128) tuint)
                                         tint)
                            (Sreturn (Some (Econst_int (Int.repr (-1)) tint)))
                            Sskip))
                        (Ssequence
                          (Ssequence
                            (Sset _t'17 (Evar _pos tuint))
                            (Scall None
                              (Evar _memcpy (Tfunction
                                              ((tptr tvoid) ::
                                               (tptr tvoid) :: tulong :: nil)
                                              (tptr tvoid) cc_default))
                              ((Efield (Evar _ch (Tstruct __189 noattr)) _b
                                 (tarray tuchar 128)) ::
                               (Ebinop Oadd (Etempvar _blob (tptr tuchar))
                                 (Etempvar _t'17 tuint) (tptr tuchar)) ::
                               (Econst_int (Int.repr 128) tuint) :: nil)))
                          (Ssequence
                            (Ssequence
                              (Sset _t'16 (Evar _pos tuint))
                              (Sassign (Evar _pos tuint)
                                (Ebinop Oadd (Etempvar _t'16 tuint)
                                  (Econst_int (Int.repr 128) tuint) tuint)))
                            (Ssequence
                              (Sloop
                                (Ssequence
                                  (Ssequence
                                    (Scall (Some _t'9)
                                      (Evar _decode_tail (Tfunction
                                                           ((tptr (Tstruct __337 noattr)) ::
                                                            (tptr tuchar) ::
                                                            tuint ::
                                                            (tptr tuint) ::
                                                            (tptr tulong) ::
                                                            (tptr tuint) ::
                                                            (tptr tuint) ::
                                                            (tptr (tptr tuchar)) ::
                                                            (tptr tuint) ::
                                                            nil) tint
                                                           cc_default))
                                      ((Etempvar _st (tptr (Tstruct __337 noattr))) ::
                                       (Etempvar _blob (tptr tuchar)) ::
                                       (Etempvar _len tuint) ::
                                       (Eaddrof (Evar _pos tuint)
                                         (tptr tuint)) ::
                                       (Eaddrof (Evar _fuel tulong)
                                         (tptr tulong)) ::
                                       (Eaddrof (Evar _nu tuint)
                                         (tptr tuint)) ::
                                       (Eaddrof (Evar _cl tuint)
                                         (tptr tuint)) ::
                                       (Eaddrof (Evar _cert (tptr tuchar))
                                         (tptr (tptr tuchar))) ::
                                       (Eaddrof (Evar _clen tuint)
                                         (tptr tuint)) :: nil))
                                    (Sset __rc__6 (Etempvar _t'9 tint)))
                                  (Sifthenelse (Ebinop One
                                                 (Etempvar __rc__6 tint)
                                                 (Econst_int (Int.repr 0) tint)
                                                 tint)
                                    (Sreturn (Some (Etempvar __rc__6 tint)))
                                    Sskip))
                                Sbreak)
                              (Ssequence
                                (Ssequence
                                  (Sset _t'11 (Evar _fuel tulong))
                                  (Ssequence
                                    (Sset _t'12 (Evar _nu tuint))
                                    (Ssequence
                                      (Sset _t'13 (Evar _cl tuint))
                                      (Ssequence
                                        (Sset _t'14
                                          (Evar _cert (tptr tuchar)))
                                        (Ssequence
                                          (Sset _t'15 (Evar _clen tuint))
                                          (Scall (Some _t'10)
                                            (Evar _hol_admit_chk_body 
                                            (Tfunction
                                              ((tptr (Tstruct __337 noattr)) ::
                                               (tptr (Tstruct __189 noattr)) ::
                                               tulong ::
                                               (tptr (Tstruct __189 noattr)) ::
                                               tuint :: tuint ::
                                               (tptr tuchar) :: tuint ::
                                               (tptr (Tstruct __189 noattr)) ::
                                               nil) tint cc_default))
                                            ((Etempvar _st (tptr (Tstruct __337 noattr))) ::
                                             (Eaddrof
                                               (Evar _ch (Tstruct __189 noattr))
                                               (tptr (Tstruct __189 noattr))) ::
                                             (Etempvar _t'11 tulong) ::
                                             (Efield
                                               (Ederef
                                                 (Etempvar _st (tptr (Tstruct __337 noattr)))
                                                 (Tstruct __337 noattr))
                                               _used_scratch
                                               (tarray (Tstruct __189 noattr) 256)) ::
                                             (Etempvar _t'12 tuint) ::
                                             (Etempvar _t'13 tuint) ::
                                             (Etempvar _t'14 (tptr tuchar)) ::
                                             (Etempvar _t'15 tuint) ::
                                             (Etempvar _out (tptr (Tstruct __189 noattr))) ::
                                             nil)))))))
                                (Sreturn (Some (Etempvar _t'10 tint)))))))))
                    Sskip)))
              (Sreturn (Some (Econst_int (Int.repr (-1)) tint))))))))))
|}.

Definition f_blob_tag := {|
  fn_return := tvoid;
  fn_callconv := cc_default;
  fn_params := ((_k, tuint) :: (_t, (tptr (tptr tuchar))) ::
                (_tl, (tptr tuint)) :: nil);
  fn_vars := nil;
  fn_temps := ((_t'2, tuint) :: (_t'1, (tptr tschar)) :: nil);
  fn_body :=
(Ssequence
  (Ssequence
    (Sifthenelse (Ebinop Oeq (Etempvar _k tuint)
                   (Econst_int (Int.repr 1) tuint) tint)
      (Sset _t'1
        (Ecast (Evar ___stringlit_7 (tarray tschar 14)) (tptr tschar)))
      (Sifthenelse (Ebinop Oeq (Etempvar _k tuint)
                     (Econst_int (Int.repr 2) tuint) tint)
        (Ssequence
          (Sset _t'1
            (Ecast (Evar ___stringlit_6 (tarray tschar 13)) (tptr tschar)))
          (Sset _t'1 (Ecast (Etempvar _t'1 (tptr tschar)) (tptr tschar))))
        (Ssequence
          (Sset _t'1
            (Ecast (Evar ___stringlit_5 (tarray tschar 13)) (tptr tschar)))
          (Sset _t'1 (Ecast (Etempvar _t'1 (tptr tschar)) (tptr tschar))))))
    (Sassign (Ederef (Etempvar _t (tptr (tptr tuchar))) (tptr tuchar))
      (Ecast (Etempvar _t'1 (tptr tschar)) (tptr tuchar))))
  (Ssequence
    (Sifthenelse (Ebinop Oeq (Etempvar _k tuint)
                   (Econst_int (Int.repr 1) tuint) tint)
      (Sset _t'2 (Ecast (Econst_int (Int.repr 14) tuint) tuint))
      (Sset _t'2 (Ecast (Econst_int (Int.repr 13) tuint) tuint)))
    (Sassign (Ederef (Etempvar _tl (tptr tuint)) tuint)
      (Etempvar _t'2 tuint))))
|}.

Definition f_advance_tip := {|
  fn_return := tvoid;
  fn_callconv := cc_default;
  fn_params := ((_st, (tptr (Tstruct __337 noattr))) ::
                (_rec, (tptr tuchar)) :: nil);
  fn_vars := ((_hv, (Tstruct __195 noattr)) :: nil);
  fn_temps := ((_t'1, tulong) :: nil);
  fn_body :=
(Ssequence
  (Scall None
    (Evar _hv2_init (Tfunction
                      ((tptr (Tstruct __195 noattr)) :: (tptr tuchar) ::
                       tuint :: nil) tvoid cc_default))
    ((Eaddrof (Evar _hv (Tstruct __195 noattr))
       (tptr (Tstruct __195 noattr))) ::
     (Ecast (Evar ___stringlit_8 (tarray tschar 16)) (tptr tuchar)) ::
     (Econst_int (Int.repr 16) tuint) :: nil))
  (Ssequence
    (Scall None
      (Evar _hv2_update (Tfunction
                          ((tptr (Tstruct __195 noattr)) :: (tptr tuchar) ::
                           tuint :: nil) tvoid cc_default))
      ((Eaddrof (Evar _hv (Tstruct __195 noattr))
         (tptr (Tstruct __195 noattr))) ::
       (Efield
         (Efield
           (Ederef (Etempvar _st (tptr (Tstruct __337 noattr)))
             (Tstruct __337 noattr)) _tip (Tstruct __189 noattr)) _b
         (tarray tuchar 128)) :: (Econst_int (Int.repr 128) tuint) :: nil))
    (Ssequence
      (Scall None
        (Evar _hv2_update (Tfunction
                            ((tptr (Tstruct __195 noattr)) ::
                             (tptr tuchar) :: tuint :: nil) tvoid cc_default))
        ((Eaddrof (Evar _hv (Tstruct __195 noattr))
           (tptr (Tstruct __195 noattr))) :: (Etempvar _rec (tptr tuchar)) ::
         (Econst_int (Int.repr 272) tuint) :: nil))
      (Ssequence
        (Scall None
          (Evar _hv2_final (Tfunction
                             ((tptr (Tstruct __195 noattr)) ::
                              (tptr tuchar) :: nil) tvoid cc_default))
          ((Eaddrof (Evar _hv (Tstruct __195 noattr))
             (tptr (Tstruct __195 noattr))) ::
           (Efield
             (Efield
               (Ederef (Etempvar _st (tptr (Tstruct __337 noattr)))
                 (Tstruct __337 noattr)) _tip (Tstruct __189 noattr)) _b
             (tarray tuchar 128)) :: nil))
        (Ssequence
          (Sset _t'1
            (Efield
              (Ederef (Etempvar _st (tptr (Tstruct __337 noattr)))
                (Tstruct __337 noattr)) _n_entries tulong))
          (Sassign
            (Efield
              (Ederef (Etempvar _st (tptr (Tstruct __337 noattr)))
                (Tstruct __337 noattr)) _n_entries tulong)
            (Ebinop Oadd (Etempvar _t'1 tulong)
              (Econst_int (Int.repr 1) tint) tulong)))))))
|}.

Definition f_commit_tx := {|
  fn_return := tint;
  fn_callconv := cc_default;
  fn_params := ((_st, (tptr (Tstruct __337 noattr))) :: (_kind, tuint) ::
                (_blob, (tptr tuchar)) :: (_len, tuint) ::
                (_d_out, (tptr (Tstruct __189 noattr))) ::
                (_rec_out, (tptr tuchar)) :: nil);
  fn_vars := ((_mk, (Tstruct __333 noattr)) ::
              (_res, (Tstruct __189 noattr)) ::
              (_rec, (tarray tuchar 272)) :: (_tag, (tptr tuchar)) ::
              (_tlen, tuint) :: nil);
  fn_temps := ((_rc, tint) :: (_t'3, tuchar) :: (_t'2, tuchar) ::
               (_t'1, tint) :: (_t'6, tulong) :: (_t'5, tuint) ::
               (_t'4, (tptr tuchar)) :: nil);
  fn_body :=
(Ssequence
  (Scall None
    (Evar _hol_mark (Tfunction
                      ((tptr (Tstruct __337 noattr)) ::
                       (tptr (Tstruct __333 noattr)) :: nil) tvoid
                      cc_default))
    ((Etempvar _st (tptr (Tstruct __337 noattr))) ::
     (Eaddrof (Evar _mk (Tstruct __333 noattr))
       (tptr (Tstruct __333 noattr))) :: nil))
  (Ssequence
    (Ssequence
      (Scall (Some _t'1)
        (Evar _apply_kind (Tfunction
                            ((tptr (Tstruct __337 noattr)) :: tuint ::
                             (tptr tuchar) :: tuint ::
                             (tptr (Tstruct __189 noattr)) :: nil) tint
                            cc_default))
        ((Etempvar _st (tptr (Tstruct __337 noattr))) ::
         (Etempvar _kind tuint) :: (Etempvar _blob (tptr tuchar)) ::
         (Etempvar _len tuint) ::
         (Eaddrof (Evar _res (Tstruct __189 noattr))
           (tptr (Tstruct __189 noattr))) :: nil))
      (Sset _rc (Etempvar _t'1 tint)))
    (Ssequence
      (Sifthenelse (Ebinop One (Etempvar _rc tint)
                     (Econst_int (Int.repr 0) tint) tint)
        (Ssequence
          (Scall None
            (Evar _hol_rollback (Tfunction
                                  ((tptr (Tstruct __337 noattr)) ::
                                   (tptr (Tstruct __333 noattr)) :: nil)
                                  tvoid cc_default))
            ((Etempvar _st (tptr (Tstruct __337 noattr))) ::
             (Eaddrof (Evar _mk (Tstruct __333 noattr))
               (tptr (Tstruct __333 noattr))) :: nil))
          (Sreturn (Some (Etempvar _rc tint))))
        Sskip)
      (Ssequence
        (Scall None
          (Evar _memcpy (Tfunction
                          ((tptr tvoid) :: (tptr tvoid) :: tulong :: nil)
                          (tptr tvoid) cc_default))
          ((Evar _rec (tarray tuchar 272)) ::
           (Evar ___stringlit_9 (tarray tschar 5)) ::
           (Econst_int (Int.repr 4) tuint) :: nil))
        (Ssequence
          (Ssequence
            (Sset _t'6
              (Efield
                (Ederef (Etempvar _st (tptr (Tstruct __337 noattr)))
                  (Tstruct __337 noattr)) _n_entries tulong))
            (Scall None
              (Evar _le_wr64 (Tfunction ((tptr tuchar) :: tulong :: nil)
                               tvoid cc_default))
              ((Ebinop Oadd (Evar _rec (tarray tuchar 272))
                 (Econst_int (Int.repr 4) tuint) (tptr tuchar)) ::
               (Etempvar _t'6 tulong) :: nil)))
          (Ssequence
            (Sassign
              (Ederef
                (Ebinop Oadd (Evar _rec (tarray tuchar 272))
                  (Econst_int (Int.repr 12) tint) (tptr tuchar)) tuchar)
              (Ecast (Etempvar _kind tuint) tuchar))
            (Ssequence
              (Ssequence
                (Ssequence
                  (Ssequence
                    (Ssequence
                      (Sset _t'2
                        (Ecast (Econst_int (Int.repr 0) tuint) tuchar))
                      (Sassign
                        (Ederef
                          (Ebinop Oadd (Evar _rec (tarray tuchar 272))
                            (Econst_int (Int.repr 15) tint) (tptr tuchar))
                          tuchar) (Etempvar _t'2 tuchar)))
                    (Sset _t'3 (Ecast (Etempvar _t'2 tuchar) tuchar)))
                  (Sassign
                    (Ederef
                      (Ebinop Oadd (Evar _rec (tarray tuchar 272))
                        (Econst_int (Int.repr 14) tint) (tptr tuchar))
                      tuchar) (Etempvar _t'3 tuchar)))
                (Sassign
                  (Ederef
                    (Ebinop Oadd (Evar _rec (tarray tuchar 272))
                      (Econst_int (Int.repr 13) tint) (tptr tuchar)) tuchar)
                  (Etempvar _t'3 tuchar)))
              (Ssequence
                (Scall None
                  (Evar _blob_tag (Tfunction
                                    (tuint :: (tptr (tptr tuchar)) ::
                                     (tptr tuint) :: nil) tvoid cc_default))
                  ((Etempvar _kind tuint) ::
                   (Eaddrof (Evar _tag (tptr tuchar)) (tptr (tptr tuchar))) ::
                   (Eaddrof (Evar _tlen tuint) (tptr tuint)) :: nil))
                (Ssequence
                  (Ssequence
                    (Sset _t'4 (Evar _tag (tptr tuchar)))
                    (Ssequence
                      (Sset _t'5 (Evar _tlen tuint))
                      (Scall None
                        (Evar _hv2_hash (Tfunction
                                          ((tptr tuchar) :: tuint ::
                                           (tptr tuchar) :: tuint ::
                                           (tptr tuchar) :: nil) tvoid
                                          cc_default))
                        ((Etempvar _t'4 (tptr tuchar)) ::
                         (Etempvar _t'5 tuint) ::
                         (Etempvar _blob (tptr tuchar)) ::
                         (Etempvar _len tuint) ::
                         (Ebinop Oadd (Evar _rec (tarray tuchar 272))
                           (Econst_int (Int.repr 16) tuint) (tptr tuchar)) ::
                         nil))))
                  (Ssequence
                    (Scall None
                      (Evar _memcpy (Tfunction
                                      ((tptr tvoid) :: (tptr tvoid) ::
                                       tulong :: nil) (tptr tvoid)
                                      cc_default))
                      ((Ebinop Oadd (Evar _rec (tarray tuchar 272))
                         (Econst_int (Int.repr 144) tuint) (tptr tuchar)) ::
                       (Efield (Evar _res (Tstruct __189 noattr)) _b
                         (tarray tuchar 128)) ::
                       (Econst_int (Int.repr 128) tuint) :: nil))
                    (Ssequence
                      (Scall None
                        (Evar _advance_tip (Tfunction
                                             ((tptr (Tstruct __337 noattr)) ::
                                              (tptr tuchar) :: nil) tvoid
                                             cc_default))
                        ((Etempvar _st (tptr (Tstruct __337 noattr))) ::
                         (Evar _rec (tarray tuchar 272)) :: nil))
                      (Ssequence
                        (Sifthenelse (Ebinop One
                                       (Etempvar _d_out (tptr (Tstruct __189 noattr)))
                                       (Ecast (Econst_int (Int.repr 0) tint)
                                         (tptr tvoid)) tint)
                          (Sassign
                            (Ederef
                              (Etempvar _d_out (tptr (Tstruct __189 noattr)))
                              (Tstruct __189 noattr))
                            (Evar _res (Tstruct __189 noattr)))
                          Sskip)
                        (Ssequence
                          (Sifthenelse (Ebinop One
                                         (Etempvar _rec_out (tptr tuchar))
                                         (Ecast
                                           (Econst_int (Int.repr 0) tint)
                                           (tptr tvoid)) tint)
                            (Scall None
                              (Evar _memcpy (Tfunction
                                              ((tptr tvoid) ::
                                               (tptr tvoid) :: tulong :: nil)
                                              (tptr tvoid) cc_default))
                              ((Etempvar _rec_out (tptr tuchar)) ::
                               (Evar _rec (tarray tuchar 272)) ::
                               (Econst_int (Int.repr 272) tuint) :: nil))
                            Sskip)
                          (Sreturn (Some (Econst_int (Int.repr 0) tint))))))))))))))))
|}.

Definition f_core_c_admit := {|
  fn_return := tint;
  fn_callconv := cc_default;
  fn_params := ((_st, (tptr (Tstruct __337 noattr))) :: (_k, tuint) ::
                (_b, (tptr tuchar)) :: (_l, tuint) ::
                (_t, (tptr (Tstruct __189 noattr))) :: (_r, (tptr tuchar)) ::
                nil);
  fn_vars := nil;
  fn_temps := ((_t'3, tint) :: (_t'2, tint) :: (_t'1, tint) :: nil);
  fn_body :=
(Ssequence
  (Ssequence
    (Sifthenelse (Ebinop Oeq (Etempvar _k tuint)
                   (Econst_int (Int.repr 1) tuint) tint)
      (Sset _t'1 (Econst_int (Int.repr 1) tint))
      (Sset _t'1
        (Ecast
          (Ebinop Oeq (Etempvar _k tuint) (Econst_int (Int.repr 3) tuint)
            tint) tbool)))
    (Sifthenelse (Etempvar _t'1 tint)
      (Ssequence
        (Scall (Some _t'3)
          (Evar _commit_tx (Tfunction
                             ((tptr (Tstruct __337 noattr)) :: tuint ::
                              (tptr tuchar) :: tuint ::
                              (tptr (Tstruct __189 noattr)) ::
                              (tptr tuchar) :: nil) tint cc_default))
          ((Etempvar _st (tptr (Tstruct __337 noattr))) ::
           (Etempvar _k tuint) :: (Etempvar _b (tptr tuchar)) ::
           (Etempvar _l tuint) ::
           (Etempvar _t (tptr (Tstruct __189 noattr))) ::
           (Etempvar _r (tptr tuchar)) :: nil))
        (Sset _t'2 (Ecast (Etempvar _t'3 tint) tint)))
      (Sset _t'2 (Ecast (Econst_int (Int.repr (-1)) tint) tint))))
  (Sreturn (Some (Etempvar _t'2 tint))))
|}.

Definition f_core_c_register_checker := {|
  fn_return := tint;
  fn_callconv := cc_default;
  fn_params := ((_st, (tptr (Tstruct __337 noattr))) ::
                (_b, (tptr tuchar)) :: (_l, tuint) ::
                (_c, (tptr (Tstruct __189 noattr))) :: (_r, (tptr tuchar)) ::
                nil);
  fn_vars := nil;
  fn_temps := ((_t'1, tint) :: nil);
  fn_body :=
(Ssequence
  (Scall (Some _t'1)
    (Evar _commit_tx (Tfunction
                       ((tptr (Tstruct __337 noattr)) :: tuint ::
                        (tptr tuchar) :: tuint ::
                        (tptr (Tstruct __189 noattr)) :: (tptr tuchar) ::
                        nil) tint cc_default))
    ((Etempvar _st (tptr (Tstruct __337 noattr))) ::
     (Econst_int (Int.repr 2) tuint) :: (Etempvar _b (tptr tuchar)) ::
     (Etempvar _l tuint) :: (Etempvar _c (tptr (Tstruct __189 noattr))) ::
     (Etempvar _r (tptr tuchar)) :: nil))
  (Sreturn (Some (Etempvar _t'1 tint))))
|}.

Definition f_core_c_replay := {|
  fn_return := tint;
  fn_callconv := cc_default;
  fn_params := ((_st, (tptr (Tstruct __337 noattr))) ::
                (_rec, (tptr tuchar)) :: (_blob, (tptr tuchar)) ::
                (_len, tuint) :: nil);
  fn_vars := ((_mk, (Tstruct __333 noattr)) :: (_tag, (tptr tuchar)) ::
              (_tlen, tuint) :: (_bh, (Tstruct __189 noattr)) ::
              (_res, (Tstruct __189 noattr)) :: nil);
  fn_temps := ((_kind, tuint) :: (_rc, tint) :: (_t'11, tint) ::
               (_t'10, tint) :: (_t'9, tint) :: (_t'8, tulong) ::
               (_t'7, tint) :: (_t'6, tint) :: (_t'5, tint) ::
               (_t'4, tint) :: (_t'3, tint) :: (_t'2, tint) ::
               (_t'1, tint) :: (_t'18, tuchar) :: (_t'17, tuchar) ::
               (_t'16, tuchar) :: (_t'15, tuchar) :: (_t'14, tulong) ::
               (_t'13, tuint) :: (_t'12, (tptr tuchar)) :: nil);
  fn_body :=
(Ssequence
  (Ssequence
    (Sset _t'18
      (Ederef
        (Ebinop Oadd (Etempvar _rec (tptr tuchar))
          (Econst_int (Int.repr 12) tint) (tptr tuchar)) tuchar))
    (Sset _kind (Ecast (Etempvar _t'18 tuchar) tuint)))
  (Ssequence
    (Ssequence
      (Ssequence
        (Ssequence
          (Ssequence
            (Ssequence
              (Ssequence
                (Ssequence
                  (Scall (Some _t'1)
                    (Evar _memcmp (Tfunction
                                    ((tptr tvoid) :: (tptr tvoid) ::
                                     tulong :: nil) tint cc_default))
                    ((Etempvar _rec (tptr tuchar)) ::
                     (Evar ___stringlit_9 (tarray tschar 5)) ::
                     (Econst_int (Int.repr 4) tuint) :: nil))
                  (Sifthenelse (Ebinop One (Etempvar _t'1 tint)
                                 (Econst_int (Int.repr 0) tint) tint)
                    (Sset _t'2 (Econst_int (Int.repr 1) tint))
                    (Ssequence
                      (Sset _t'17
                        (Ederef
                          (Ebinop Oadd (Etempvar _rec (tptr tuchar))
                            (Econst_int (Int.repr 13) tint) (tptr tuchar))
                          tuchar))
                      (Sset _t'2 (Ecast (Etempvar _t'17 tuchar) tbool)))))
                (Sifthenelse (Etempvar _t'2 tint)
                  (Sset _t'3 (Econst_int (Int.repr 1) tint))
                  (Ssequence
                    (Sset _t'16
                      (Ederef
                        (Ebinop Oadd (Etempvar _rec (tptr tuchar))
                          (Econst_int (Int.repr 14) tint) (tptr tuchar))
                        tuchar))
                    (Sset _t'3 (Ecast (Etempvar _t'16 tuchar) tbool)))))
              (Sifthenelse (Etempvar _t'3 tint)
                (Sset _t'4 (Econst_int (Int.repr 1) tint))
                (Ssequence
                  (Sset _t'15
                    (Ederef
                      (Ebinop Oadd (Etempvar _rec (tptr tuchar))
                        (Econst_int (Int.repr 15) tint) (tptr tuchar))
                      tuchar))
                  (Sset _t'4 (Ecast (Etempvar _t'15 tuchar) tbool)))))
            (Sifthenelse (Etempvar _t'4 tint)
              (Sset _t'5 (Econst_int (Int.repr 1) tint))
              (Sset _t'5
                (Ecast
                  (Ebinop Olt (Etempvar _kind tuint)
                    (Econst_int (Int.repr 1) tuint) tint) tbool))))
          (Sifthenelse (Etempvar _t'5 tint)
            (Sset _t'6 (Econst_int (Int.repr 1) tint))
            (Sset _t'6
              (Ecast
                (Ebinop Ogt (Etempvar _kind tuint)
                  (Econst_int (Int.repr 3) tuint) tint) tbool))))
        (Sifthenelse (Etempvar _t'6 tint)
          (Sset _t'7 (Econst_int (Int.repr 1) tint))
          (Ssequence
            (Scall (Some _t'8)
              (Evar _le_rd64 (Tfunction ((tptr tuchar) :: nil) tulong
                               cc_default))
              ((Ebinop Oadd (Etempvar _rec (tptr tuchar))
                 (Econst_int (Int.repr 4) tuint) (tptr tuchar)) :: nil))
            (Ssequence
              (Sset _t'14
                (Efield
                  (Ederef (Etempvar _st (tptr (Tstruct __337 noattr)))
                    (Tstruct __337 noattr)) _n_entries tulong))
              (Sset _t'7
                (Ecast
                  (Ebinop One (Etempvar _t'8 tulong) (Etempvar _t'14 tulong)
                    tint) tbool))))))
      (Sifthenelse (Etempvar _t'7 tint)
        (Sreturn (Some (Econst_int (Int.repr (-13)) tint)))
        (Sifthenelse (Ebinop Ogt (Etempvar _len tuint)
                       (Econst_int (Int.repr 16777216) tint) tint)
          (Sreturn (Some (Econst_int (Int.repr (-2)) tint)))
          Sskip)))
    (Ssequence
      (Scall None
        (Evar _blob_tag (Tfunction
                          (tuint :: (tptr (tptr tuchar)) :: (tptr tuint) ::
                           nil) tvoid cc_default))
        ((Etempvar _kind tuint) ::
         (Eaddrof (Evar _tag (tptr tuchar)) (tptr (tptr tuchar))) ::
         (Eaddrof (Evar _tlen tuint) (tptr tuint)) :: nil))
      (Ssequence
        (Ssequence
          (Sset _t'12 (Evar _tag (tptr tuchar)))
          (Ssequence
            (Sset _t'13 (Evar _tlen tuint))
            (Scall None
              (Evar _hv2_hash (Tfunction
                                ((tptr tuchar) :: tuint :: (tptr tuchar) ::
                                 tuint :: (tptr tuchar) :: nil) tvoid
                                cc_default))
              ((Etempvar _t'12 (tptr tuchar)) :: (Etempvar _t'13 tuint) ::
               (Etempvar _blob (tptr tuchar)) :: (Etempvar _len tuint) ::
               (Efield (Evar _bh (Tstruct __189 noattr)) _b
                 (tarray tuchar 128)) :: nil))))
        (Ssequence
          (Ssequence
            (Scall (Some _t'9)
              (Evar _memcmp (Tfunction
                              ((tptr tvoid) :: (tptr tvoid) :: tulong :: nil)
                              tint cc_default))
              ((Efield (Evar _bh (Tstruct __189 noattr)) _b
                 (tarray tuchar 128)) ::
               (Ebinop Oadd (Etempvar _rec (tptr tuchar))
                 (Econst_int (Int.repr 16) tuint) (tptr tuchar)) ::
               (Econst_int (Int.repr 128) tuint) :: nil))
            (Sifthenelse (Ebinop One (Etempvar _t'9 tint)
                           (Econst_int (Int.repr 0) tint) tint)
              (Sreturn (Some (Econst_int (Int.repr (-13)) tint)))
              Sskip))
          (Ssequence
            (Scall None
              (Evar _hol_mark (Tfunction
                                ((tptr (Tstruct __337 noattr)) ::
                                 (tptr (Tstruct __333 noattr)) :: nil) tvoid
                                cc_default))
              ((Etempvar _st (tptr (Tstruct __337 noattr))) ::
               (Eaddrof (Evar _mk (Tstruct __333 noattr))
                 (tptr (Tstruct __333 noattr))) :: nil))
            (Ssequence
              (Ssequence
                (Scall (Some _t'10)
                  (Evar _apply_kind (Tfunction
                                      ((tptr (Tstruct __337 noattr)) ::
                                       tuint :: (tptr tuchar) :: tuint ::
                                       (tptr (Tstruct __189 noattr)) :: nil)
                                      tint cc_default))
                  ((Etempvar _st (tptr (Tstruct __337 noattr))) ::
                   (Etempvar _kind tuint) ::
                   (Etempvar _blob (tptr tuchar)) :: (Etempvar _len tuint) ::
                   (Eaddrof (Evar _res (Tstruct __189 noattr))
                     (tptr (Tstruct __189 noattr))) :: nil))
                (Sset _rc (Etempvar _t'10 tint)))
              (Ssequence
                (Sifthenelse (Ebinop One (Etempvar _rc tint)
                               (Econst_int (Int.repr 0) tint) tint)
                  (Ssequence
                    (Scall None
                      (Evar _hol_rollback (Tfunction
                                            ((tptr (Tstruct __337 noattr)) ::
                                             (tptr (Tstruct __333 noattr)) ::
                                             nil) tvoid cc_default))
                      ((Etempvar _st (tptr (Tstruct __337 noattr))) ::
                       (Eaddrof (Evar _mk (Tstruct __333 noattr))
                         (tptr (Tstruct __333 noattr))) :: nil))
                    (Sreturn (Some (Etempvar _rc tint))))
                  (Ssequence
                    (Scall (Some _t'11)
                      (Evar _memcmp (Tfunction
                                      ((tptr tvoid) :: (tptr tvoid) ::
                                       tulong :: nil) tint cc_default))
                      ((Efield (Evar _res (Tstruct __189 noattr)) _b
                         (tarray tuchar 128)) ::
                       (Ebinop Oadd (Etempvar _rec (tptr tuchar))
                         (Econst_int (Int.repr 144) tuint) (tptr tuchar)) ::
                       (Econst_int (Int.repr 128) tuint) :: nil))
                    (Sifthenelse (Ebinop One (Etempvar _t'11 tint)
                                   (Econst_int (Int.repr 0) tint) tint)
                      (Ssequence
                        (Scall None
                          (Evar _hol_rollback (Tfunction
                                                ((tptr (Tstruct __337 noattr)) ::
                                                 (tptr (Tstruct __333 noattr)) ::
                                                 nil) tvoid cc_default))
                          ((Etempvar _st (tptr (Tstruct __337 noattr))) ::
                           (Eaddrof (Evar _mk (Tstruct __333 noattr))
                             (tptr (Tstruct __333 noattr))) :: nil))
                        (Sreturn (Some (Econst_int (Int.repr (-13)) tint))))
                      Sskip)))
                (Ssequence
                  (Scall None
                    (Evar _advance_tip (Tfunction
                                         ((tptr (Tstruct __337 noattr)) ::
                                          (tptr tuchar) :: nil) tvoid
                                         cc_default))
                    ((Etempvar _st (tptr (Tstruct __337 noattr))) ::
                     (Etempvar _rec (tptr tuchar)) :: nil))
                  (Sreturn (Some (Econst_int (Int.repr 0) tint))))))))))))
|}.

Definition f_core_c_thm_canon := {|
  fn_return := tint;
  fn_callconv := cc_default;
  fn_params := ((_st, (tptr (Tstruct __337 noattr))) ::
                (_d, (tptr (Tstruct __189 noattr))) ::
                (_out, (tptr tuchar)) :: (_cap, tuint) ::
                (_len, (tptr tuint)) :: (_axioms, (tptr tuint)) :: nil);
  fn_vars := ((_pos, tuint) :: nil);
  fn_temps := ((_hit, tuint) :: (__rc, tint) :: (_t'2, tint) ::
               (_t'1, tuint) :: (_t'5, tuint) :: (_t'4, tuint) ::
               (_t'3, tuint) :: nil);
  fn_body :=
(Ssequence
  (Ssequence
    (Scall (Some _t'1)
      (Evar _hol_find_thm (Tfunction
                            ((tptr (Tstruct __337 noattr)) ::
                             (tptr (Tstruct __189 noattr)) :: nil) tuint
                            cc_default))
      ((Etempvar _st (tptr (Tstruct __337 noattr))) ::
       (Etempvar _d (tptr (Tstruct __189 noattr))) :: nil))
    (Sset _hit (Etempvar _t'1 tuint)))
  (Ssequence
    (Sassign (Evar _pos tuint) (Econst_int (Int.repr 0) tuint))
    (Ssequence
      (Sifthenelse (Ebinop Oeq (Etempvar _hit tuint)
                     (Econst_int (Int.repr (-1)) tuint) tint)
        (Sreturn (Some (Econst_int (Int.repr (-3)) tint)))
        Sskip)
      (Ssequence
        (Sloop
          (Ssequence
            (Ssequence
              (Ssequence
                (Sset _t'5
                  (Efield
                    (Ederef
                      (Ebinop Oadd
                        (Efield
                          (Ederef
                            (Etempvar _st (tptr (Tstruct __337 noattr)))
                            (Tstruct __337 noattr)) _thms
                          (tarray (Tstruct __317 noattr) 262144))
                        (Etempvar _hit tuint) (tptr (Tstruct __317 noattr)))
                      (Tstruct __317 noattr)) _concl tuint))
                (Scall (Some _t'2)
                  (Evar _canon_emit (Tfunction
                                      ((tptr (Tstruct __337 noattr)) ::
                                       tuint :: tuint ::
                                       (tptr (Tstruct __195 noattr)) ::
                                       (tptr tuchar) :: tuint ::
                                       (tptr tuint) :: nil) tint cc_default))
                  ((Etempvar _st (tptr (Tstruct __337 noattr))) ::
                   (Econst_int (Int.repr 1) tuint) ::
                   (Etempvar _t'5 tuint) ::
                   (Ecast (Econst_int (Int.repr 0) tint) (tptr tvoid)) ::
                   (Etempvar _out (tptr tuchar)) :: (Etempvar _cap tuint) ::
                   (Eaddrof (Evar _pos tuint) (tptr tuint)) :: nil)))
              (Sset __rc (Etempvar _t'2 tint)))
            (Sifthenelse (Ebinop One (Etempvar __rc tint)
                           (Econst_int (Int.repr 0) tint) tint)
              (Sreturn (Some (Etempvar __rc tint)))
              Sskip))
          Sbreak)
        (Ssequence
          (Sifthenelse (Ebinop One (Etempvar _len (tptr tuint))
                         (Ecast (Econst_int (Int.repr 0) tint) (tptr tvoid))
                         tint)
            (Ssequence
              (Sset _t'4 (Evar _pos tuint))
              (Sassign (Ederef (Etempvar _len (tptr tuint)) tuint)
                (Etempvar _t'4 tuint)))
            Sskip)
          (Ssequence
            (Sifthenelse (Ebinop One (Etempvar _axioms (tptr tuint))
                           (Ecast (Econst_int (Int.repr 0) tint)
                             (tptr tvoid)) tint)
              (Ssequence
                (Sset _t'3
                  (Efield
                    (Ederef
                      (Ebinop Oadd
                        (Efield
                          (Ederef
                            (Etempvar _st (tptr (Tstruct __337 noattr)))
                            (Tstruct __337 noattr)) _thms
                          (tarray (Tstruct __317 noattr) 262144))
                        (Etempvar _hit tuint) (tptr (Tstruct __317 noattr)))
                      (Tstruct __317 noattr)) _axioms tuint))
                (Sassign (Ederef (Etempvar _axioms (tptr tuint)) tuint)
                  (Etempvar _t'3 tuint)))
              Sskip)
            (Sreturn (Some (Econst_int (Int.repr 0) tint)))))))))
|}.

Definition composites : list composite_definition :=
(Composite __189 Struct (Member_plain _b (tarray tuchar 128) :: nil) noattr ::
 Composite __191 Struct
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
   noattr ::
 Composite __309 Struct
   (Member_plain _tag tuchar :: Member_plain _pad tuchar ::
    Member_plain _depth tushort :: Member_plain _a tuint ::
    Member_plain _off tuint :: Member_plain _n tuint ::
    Member_plain _max_tyvar tint :: nil)
   noattr ::
 Composite __311 Struct
   (Member_plain _tag tuchar :: Member_plain _has_fvar tuchar ::
    Member_plain _depth tushort :: Member_plain _a tuint ::
    Member_plain _b tuint :: Member_plain _n tuint ::
    Member_plain _ty tuint :: Member_plain _bvar_depth tuint ::
    Member_plain _max_tyvar tint :: nil)
   noattr ::
 Composite __313 Struct
   (Member_plain _ext_id tuint :: Member_plain _arity tushort ::
    Member_plain _kind tuchar :: Member_plain _pad tuchar ::
    Member_plain _abs_idx tuint :: Member_plain _rep_idx tuint ::
    Member_plain _rep_abs_thm tuint :: Member_plain _abs_rep_thm tuint ::
    nil)
   noattr ::
 Composite __315 Struct
   (Member_plain _ext_id tuint :: Member_plain _arity tushort ::
    Member_plain _kind tuchar :: Member_plain _pad tuchar ::
    Member_plain _ty tuint :: Member_plain _rhs tuint ::
    Member_plain _owner tuint :: nil)
   noattr ::
 Composite __317 Struct
   (Member_plain _digest (Tstruct __189 noattr) ::
    Member_plain _concl tuint :: Member_plain _axioms tuint :: nil)
   noattr ::
 Composite __319 Struct
   (Member_plain _hyp_off tuint :: Member_plain _hyp_len tuint ::
    Member_plain _concl tuint :: Member_plain _axioms tuint :: nil)
   noattr ::
 Composite __321 Struct
   (Member_plain _hash (Tstruct __189 noattr) ::
    Member_plain _code_off tuint :: Member_plain _n_instrs tuint ::
    Member_plain _sound_thm tuint :: nil)
   noattr ::
 Composite __323 Struct
   (Member_plain _status tuint :: Member_plain _trap tuint ::
    Member_plain _pc tuint :: Member_plain _pad tuint ::
    Member_plain _fuel_used tulong :: nil)
   noattr ::
 Composite __325 Struct
   (Member_plain _ep tuint :: Member_plain _ka tuint ::
    Member_plain _kb tuint :: Member_plain _val tuint :: nil)
   noattr ::
 Composite __327 Struct
   (Member_plain _ep tuint ::
    Member_plain _t (tarray (Tstruct __325 noattr) 524288) :: nil)
   noattr ::
 Composite __329 Struct
   (Member_plain _id tuint :: Member_plain _lvl tuint ::
    Member_plain _base tuint :: Member_plain _ch tushort ::
    Member_plain _entered tushort :: nil)
   noattr ::
 Composite __331 Struct
   (Member_plain _ep tuint :: Member_plain _id tuint ::
    Member_plain _ty tuint :: Member_plain _repl tuint :: nil)
   noattr ::
 Composite __333 Struct
   (Member_plain _n_types tuint :: Member_plain _n_ty_args tuint ::
    Member_plain _n_terms tuint :: Member_plain _n_ctors tuint ::
    Member_plain _n_consts tuint :: Member_plain _n_thms tuint ::
    Member_plain _n_checkers tuint :: Member_plain _n_chk_code tuint :: nil)
   noattr ::
 Composite __337 Struct
   (Member_plain _initialized tuint :: Member_plain _ty_bool tuint ::
    Member_plain _ty_ind tuint :: Member_plain _mem_hi tuint ::
    Member_plain _vis_ep tuint :: Member_plain _tyvar_ep_cur tuint ::
    Member_plain _sub_ep_cur tuint :: Member_plain _n_types tuint ::
    Member_plain _n_ty_args tuint :: Member_plain _n_terms tuint ::
    Member_plain _n_ctors tuint :: Member_plain _n_consts tuint ::
    Member_plain _n_thms tuint :: Member_plain _n_checkers tuint ::
    Member_plain _n_chk_code tuint :: Member_plain _n_steps tuint ::
    Member_plain _n_hyps tuint :: Member_plain _n_pool_ty tuint ::
    Member_plain _n_pool_tm tuint :: Member_plain _n_entries tulong ::
    Member_plain _tip (Tstruct __189 noattr) ::
    Member_plain _used_scratch (tarray (Tstruct __189 noattr) 256) ::
    Member_plain _last_vm (Tstruct __323 noattr) ::
    Member_plain _types (tarray (Tstruct __309 noattr) 1048576) ::
    Member_plain _ty_args (tarray tuint 2097152) ::
    Member_plain _terms (tarray (Tstruct __311 noattr) 4194304) ::
    Member_plain _ctors (tarray (Tstruct __313 noattr) 16384) ::
    Member_plain _consts (tarray (Tstruct __315 noattr) 131072) ::
    Member_plain _thms (tarray (Tstruct __317 noattr) 262144) ::
    Member_plain _checkers (tarray (Tstruct __321 noattr) 4096) ::
    Member_plain _chk_code (tarray tuchar 16777216) ::
    Member_plain _ht_ty_h (tarray tuint 1048576) ::
    Member_plain _ht_ty_n (tarray tuint 1048576) ::
    Member_plain _ht_tm_h (tarray tuint 4194304) ::
    Member_plain _ht_tm_n (tarray tuint 4194304) ::
    Member_plain _ht_ct_h (tarray tuint 16384) ::
    Member_plain _ht_ct_n (tarray tuint 16384) ::
    Member_plain _ht_cn_h (tarray tuint 131072) ::
    Member_plain _ht_cn_n (tarray tuint 131072) ::
    Member_plain _ht_th_h (tarray tuint 262144) ::
    Member_plain _ht_th_n (tarray tuint 262144) ::
    Member_plain _ht_ck_h (tarray tuint 4096) ::
    Member_plain _ht_ck_n (tarray tuint 4096) ::
    Member_plain _steps (tarray (Tstruct __319 noattr) 262144) ::
    Member_plain _hyp_pool (tarray tuint 1048576) ::
    Member_plain _pool_ty (tarray tuint 4194304) ::
    Member_plain _pool_tm (tarray tuint 2097152) ::
    Member_plain _vm_mem (tarray tuchar 8388608) ::
    Member_plain _tm_memo (Tstruct __327 noattr) ::
    Member_plain _ty_memo (Tstruct __327 noattr) ::
    Member_plain _bw_memo (Tstruct __327 noattr) ::
    Member_plain _tm_stk (tarray (Tstruct __329 noattr) 1040) ::
    Member_plain _ty_stk (tarray (Tstruct __329 noattr) 1040) ::
    Member_plain _bw_n (tarray tuint 2064) ::
    Member_plain _bw_l (tarray tuint 2064) ::
    Member_plain _val_stk (tarray tuint 65600) ::
    Member_plain _ty_val_stk (tarray tuint 65600) ::
    Member_plain _vis_ty (tarray tuint 1048576) ::
    Member_plain _vis_tm (tarray tuint 4194304) ::
    Member_plain _vis_ct (tarray tuint 16384) ::
    Member_plain _vis_cn (tarray tuint 131072) ::
    Member_plain _tyvar_ep (tarray tuint 65536) ::
    Member_plain _tyvar_val (tarray tuint 65536) ::
    Member_plain _sub_ht (tarray (Tstruct __331 noattr) 16384) ::
    Member_plain _dg_keys (tarray tulong 131072) ::
    Member_plain _sig_ct (tarray tuint 16384) ::
    Member_plain _sig_cn (tarray tuint 131072) ::
    Member_plain _prog_lvl (tarray tuint 65536) ::
    Member_plain _c_stk_k (tarray tuint 1040) ::
    Member_plain _c_stk_id (tarray tuint 1040) ::
    Member_plain _c_stk_ch (tarray tuint 1040) :: nil)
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
     cc_default)) :: (___stringlit_4, Gvar v___stringlit_4) ::
 (___stringlit_8, Gvar v___stringlit_8) ::
 (___stringlit_6, Gvar v___stringlit_6) ::
 (___stringlit_9, Gvar v___stringlit_9) ::
 (___stringlit_5, Gvar v___stringlit_5) ::
 (___stringlit_2, Gvar v___stringlit_2) ::
 (___stringlit_1, Gvar v___stringlit_1) ::
 (___stringlit_7, Gvar v___stringlit_7) ::
 (___stringlit_3, Gvar v___stringlit_3) ::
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
 (_hv2_init,
   Gfun(External (EF_external "hv2_init"
                   (mksignature (AST.Xptr :: AST.Xptr :: AST.Xint :: nil)
                     AST.Xvoid cc_default))
     ((tptr (Tstruct __195 noattr)) :: (tptr tuchar) :: tuint :: nil) tvoid
     cc_default)) ::
 (_hv2_update,
   Gfun(External (EF_external "hv2_update"
                   (mksignature (AST.Xptr :: AST.Xptr :: AST.Xint :: nil)
                     AST.Xvoid cc_default))
     ((tptr (Tstruct __195 noattr)) :: (tptr tuchar) :: tuint :: nil) tvoid
     cc_default)) ::
 (_hv2_final,
   Gfun(External (EF_external "hv2_final"
                   (mksignature (AST.Xptr :: AST.Xptr :: nil) AST.Xvoid
                     cc_default))
     ((tptr (Tstruct __195 noattr)) :: (tptr tuchar) :: nil) tvoid
     cc_default)) ::
 (_hv2_hash,
   Gfun(External (EF_external "hv2_hash"
                   (mksignature
                     (AST.Xptr :: AST.Xint :: AST.Xptr :: AST.Xint ::
                      AST.Xptr :: nil) AST.Xvoid cc_default))
     ((tptr tuchar) :: tuint :: (tptr tuchar) :: tuint :: (tptr tuchar) ::
      nil) tvoid cc_default)) ::
 (_le_rd16,
   Gfun(External (EF_external "le_rd16"
                   (mksignature (AST.Xptr :: nil) AST.Xint16unsigned
                     cc_default)) ((tptr tuchar) :: nil) tushort cc_default)) ::
 (_le_rd32,
   Gfun(External (EF_external "le_rd32"
                   (mksignature (AST.Xptr :: nil) AST.Xint cc_default))
     ((tptr tuchar) :: nil) tuint cc_default)) ::
 (_le_rd64,
   Gfun(External (EF_external "le_rd64"
                   (mksignature (AST.Xptr :: nil) AST.Xlong cc_default))
     ((tptr tuchar) :: nil) tulong cc_default)) ::
 (_le_wr16,
   Gfun(External (EF_external "le_wr16"
                   (mksignature (AST.Xptr :: AST.Xint16unsigned :: nil)
                     AST.Xvoid cc_default)) ((tptr tuchar) :: tushort :: nil)
     tvoid cc_default)) ::
 (_le_wr32,
   Gfun(External (EF_external "le_wr32"
                   (mksignature (AST.Xptr :: AST.Xint :: nil) AST.Xvoid
                     cc_default)) ((tptr tuchar) :: tuint :: nil) tvoid
     cc_default)) ::
 (_le_wr64,
   Gfun(External (EF_external "le_wr64"
                   (mksignature (AST.Xptr :: AST.Xlong :: nil) AST.Xvoid
                     cc_default)) ((tptr tuchar) :: tulong :: nil) tvoid
     cc_default)) ::
 (_hol_mark,
   Gfun(External (EF_external "hol_mark"
                   (mksignature (AST.Xptr :: AST.Xptr :: nil) AST.Xvoid
                     cc_default))
     ((tptr (Tstruct __337 noattr)) :: (tptr (Tstruct __333 noattr)) :: nil)
     tvoid cc_default)) ::
 (_hol_rollback,
   Gfun(External (EF_external "hol_rollback"
                   (mksignature (AST.Xptr :: AST.Xptr :: nil) AST.Xvoid
                     cc_default))
     ((tptr (Tstruct __337 noattr)) :: (tptr (Tstruct __333 noattr)) :: nil)
     tvoid cc_default)) ::
 (_hol_find_ctor,
   Gfun(External (EF_external "hol_find_ctor"
                   (mksignature (AST.Xptr :: AST.Xint :: nil) AST.Xint
                     cc_default))
     ((tptr (Tstruct __337 noattr)) :: tuint :: nil) tuint cc_default)) ::
 (_hol_find_const,
   Gfun(External (EF_external "hol_find_const"
                   (mksignature (AST.Xptr :: AST.Xint :: nil) AST.Xint
                     cc_default))
     ((tptr (Tstruct __337 noattr)) :: tuint :: nil) tuint cc_default)) ::
 (_hol_find_thm,
   Gfun(External (EF_external "hol_find_thm"
                   (mksignature (AST.Xptr :: AST.Xptr :: nil) AST.Xint
                     cc_default))
     ((tptr (Tstruct __337 noattr)) :: (tptr (Tstruct __189 noattr)) :: nil)
     tuint cc_default)) ::
 (_hol_mk_ty,
   Gfun(External (EF_external "hol_mk_ty"
                   (mksignature
                     (AST.Xptr :: AST.Xint8unsigned :: AST.Xint ::
                      AST.Xptr :: AST.Xint16unsigned :: AST.Xptr :: nil)
                     AST.Xint cc_default))
     ((tptr (Tstruct __337 noattr)) :: tuchar :: tuint :: (tptr tuint) ::
      tushort :: (tptr tuint) :: nil) tint cc_default)) ::
 (_hol_mk_tm,
   Gfun(External (EF_external "hol_mk_tm"
                   (mksignature
                     (AST.Xptr :: AST.Xint8unsigned :: AST.Xint ::
                      AST.Xint :: AST.Xptr :: AST.Xint16unsigned ::
                      AST.Xptr :: nil) AST.Xint cc_default))
     ((tptr (Tstruct __337 noattr)) :: tuchar :: tuint :: tuint ::
      (tptr tuint) :: tushort :: (tptr tuint) :: nil) tint cc_default)) ::
 (_hol_insert_thm,
   Gfun(External (EF_external "hol_insert_thm"
                   (mksignature
                     (AST.Xptr :: AST.Xint :: AST.Xint :: AST.Xptr ::
                      AST.Xptr :: nil) AST.Xint cc_default))
     ((tptr (Tstruct __337 noattr)) :: tuint :: tuint ::
      (tptr (Tstruct __189 noattr)) :: (tptr tuint) :: nil) tint cc_default)) ::
 (_hol_exec_op,
   Gfun(External (EF_external "hol_exec_op"
                   (mksignature
                     (AST.Xptr :: AST.Xint8unsigned :: AST.Xptr ::
                      AST.Xint :: AST.Xptr :: nil) AST.Xint cc_default))
     ((tptr (Tstruct __337 noattr)) :: tuchar :: (tptr tuchar) :: tuint ::
      (tptr tuint) :: nil) tint cc_default)) ::
 (_hol_admit_chk_body,
   Gfun(External (EF_external "hol_admit_chk_body"
                   (mksignature
                     (AST.Xptr :: AST.Xptr :: AST.Xlong :: AST.Xptr ::
                      AST.Xint :: AST.Xint :: AST.Xptr :: AST.Xint ::
                      AST.Xptr :: nil) AST.Xint cc_default))
     ((tptr (Tstruct __337 noattr)) :: (tptr (Tstruct __189 noattr)) ::
      tulong :: (tptr (Tstruct __189 noattr)) :: tuint :: tuint ::
      (tptr tuchar) :: tuint :: (tptr (Tstruct __189 noattr)) :: nil) tint
     cc_default)) ::
 (_hol_reg_chk_body,
   Gfun(External (EF_external "hol_reg_chk_body"
                   (mksignature
                     (AST.Xptr :: AST.Xptr :: AST.Xint :: AST.Xptr ::
                      AST.Xlong :: AST.Xptr :: AST.Xint :: AST.Xint ::
                      AST.Xptr :: AST.Xint :: AST.Xptr :: nil) AST.Xint
                     cc_default))
     ((tptr (Tstruct __337 noattr)) :: (tptr tuchar) :: tuint ::
      (tptr (Tstruct __189 noattr)) :: tulong ::
      (tptr (Tstruct __189 noattr)) :: tuint :: tuint :: (tptr tuchar) ::
      tuint :: (tptr (Tstruct __189 noattr)) :: nil) tint cc_default)) ::
 (_hol_collect_sig,
   Gfun(External (EF_external "hol_collect_sig"
                   (mksignature
                     (AST.Xptr :: AST.Xptr :: AST.Xint :: AST.Xint ::
                      AST.Xptr :: AST.Xptr :: nil) AST.Xint cc_default))
     ((tptr (Tstruct __337 noattr)) :: (tptr tuint) :: tuint :: tuint ::
      (tptr tuint) :: (tptr tuint) :: nil) tint cc_default)) ::
 (_memcpy,
   Gfun(External (EF_external "memcpy"
                   (mksignature (AST.Xptr :: AST.Xptr :: AST.Xlong :: nil)
                     AST.Xptr cc_default))
     ((tptr tvoid) :: (tptr tvoid) :: tulong :: nil) (tptr tvoid)
     cc_default)) ::
 (_memcmp,
   Gfun(External (EF_external "memcmp"
                   (mksignature (AST.Xptr :: AST.Xptr :: AST.Xlong :: nil)
                     AST.Xint cc_default))
     ((tptr tvoid) :: (tptr tvoid) :: tulong :: nil) tint cc_default)) ::
 (_rd_u8, Gfun(Internal f_rd_u8)) :: (_rd_u16, Gfun(Internal f_rd_u16)) ::
 (_rd_u32, Gfun(Internal f_rd_u32)) :: (_rd_u64, Gfun(Internal f_rd_u64)) ::
 (_emit_b, Gfun(Internal f_emit_b)) ::
 (_canon_emit, Gfun(Internal f_canon_emit)) ::
 (_canon_term_hash, Gfun(Internal f_canon_term_hash)) ::
 (_mem_wr, Gfun(Internal f_mem_wr)) ::
 (_encode_pkg_mem, Gfun(Internal f_encode_pkg_mem)) ::
 (_check_hdr, Gfun(Internal f_check_hdr)) ::
 (_decode_records, Gfun(Internal f_decode_records)) ::
 (_decode_tail, Gfun(Internal f_decode_tail)) ::
 (_apply_kind, Gfun(Internal f_apply_kind)) ::
 (_blob_tag, Gfun(Internal f_blob_tag)) ::
 (_advance_tip, Gfun(Internal f_advance_tip)) ::
 (_commit_tx, Gfun(Internal f_commit_tx)) ::
 (_core_c_admit, Gfun(Internal f_core_c_admit)) ::
 (_core_c_register_checker, Gfun(Internal f_core_c_register_checker)) ::
 (_core_c_replay, Gfun(Internal f_core_c_replay)) ::
 (_core_c_thm_canon, Gfun(Internal f_core_c_thm_canon)) :: nil).

Definition public_idents : list ident :=
(_core_c_thm_canon :: _core_c_replay :: _core_c_register_checker ::
 _core_c_admit :: _encode_pkg_mem :: _canon_term_hash :: _canon_emit ::
 _rd_u64 :: _rd_u32 :: _rd_u16 :: _rd_u8 :: _memcmp :: _memcpy ::
 _hol_collect_sig :: _hol_reg_chk_body :: _hol_admit_chk_body ::
 _hol_exec_op :: _hol_insert_thm :: _hol_mk_tm :: _hol_mk_ty ::
 _hol_find_thm :: _hol_find_const :: _hol_find_ctor :: _hol_rollback ::
 _hol_mark :: _le_wr64 :: _le_wr32 :: _le_wr16 :: _le_rd64 :: _le_rd32 ::
 _le_rd16 :: _hv2_hash :: _hv2_final :: _hv2_update :: _hv2_init ::
 ___builtin_debug :: ___builtin_write32_reversed ::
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


