/-
  proofs/lean4/CarveWave2Metatheory.lean — Zero-`sorry` Lean 4.36 Wave-2 Metatheory Proofs for Carve

  Pure Lean 4.36 standard library (zero Mathlib, zero `sorry`, zero `admit`, zero custom `axiom`,
  zero `native_decide`), machine-checked live by `lean` & `tools/verify_lean4` on every CI run.
-/

namespace CarveWave2Metatheory

-- ============================================================================
-- 16. Tier-1 Wave-2 Metatheory (`spec/carve_wave2_spec.taut`)
--     Covers `preproc/`, `front/`, `verify_c/`, `backend/kova/`, `sema/`, `ir/`,
--     and `cmd/carve/` invariants & real boundary bug-class closures (120 theorems)
-- ============================================================================

def ppExprDepthAllowed (depth maxDepth : Int) : Int :=
  if depth < maxDepth then 1 else 0

def ppU64SplitShiftValid (shift width : Int) : Int :=
  if 0 ≤ shift ∧ shift < width then 1 else 0

def ppSignedDivSafe (rhs lhsIsMin isUnsigned : Int) : Int :=
  if rhs = 0 then 0
  else if isUnsigned = 0 ∧ lhsIsMin = 1 ∧ rhs = -1 then 0
  else 1

def ppU64RadixStepValid (digit radix : Int) : Int :=
  if 0 ≤ digit ∧ digit < radix then 1 else 0

def parserPeekOffsetInBounds (pos delta tokLen : Int) : Int :=
  if pos + delta < tokLen then 1 else 0

def f64ToF32ExpClassify (exp64 : Int) : Int :=
  if exp64 = 2047 then 4
  else if exp64 ≥ 1151 then 3
  else if exp64 ≥ 897 then 2
  else if exp64 ≥ 874 then 1
  else 0

def f32RoundTiesToEvenInc (guard sticky lsb : Int) : Int :=
  if guard = 1 ∧ (sticky = 1 ∨ lsb = 1) then 1 else 0

def headerFieldLayoutInputsValid (size align explicitAlign bitWidth : Int) : Int :=
  if size < 0 ∨ explicitAlign < 0 ∨ explicitAlign > 128 ∨ bitWidth < 0 ∨ bitWidth > 64 then 0
  else if align = 1 ∨ align = 2 ∨ align = 4 ∨ align = 8 ∨ align = 16 ∨ align = 32 ∨ align = 64 ∨ align = 128 then 1
  else 0

def pcmCursorClampProgress (cur delta limit : Int) : Int :=
  if cur + delta > limit then limit else cur + delta

def pchParallelTableIdxOk (idx lenA lenB : Int) : Int :=
  if 0 ≤ idx ∧ idx < lenA ∧ idx < lenB then 1 else 0

def verifyCBvWidthSupported (bits : Int) : Int :=
  if 1 ≤ bits ∧ bits ≤ 128 then 1 else 0

def verifyCUnrollVerdictSound (ubHit boundHit exited : Int) : Int :=
  if ubHit = 1 then 2
  else if boundHit = 1 then 3
  else if exited = 1 then 1
  else 3

def verifyCContractSliceAccessOk (nonnull off sliceLen : Int) : Int :=
  if nonnull = 1 ∧ 0 ≤ off ∧ off < sliceLen then 1 else 0

def kovaKbcStreamAppendSafe (curLen addBytes maxBytes : Int) : Int :=
  if curLen + addBytes ≤ maxBytes then 1 else 0

def kovaKbcV2TrailerOffsetOk (bodyLen trailerLen totalLen : Int) : Int :=
  if bodyLen + trailerLen = totalLen then 1 else 0

def kovaOptLevelValid (optCode : Int) : Int :=
  if 0 ≤ optCode ∧ optCode ≤ 5 then 1 else 0

def semaMaskExtendWidthOk (bitWidth : Int) : Int :=
  if 1 ≤ bitWidth ∧ bitWidth ≤ 64 then 1 else 0

def semaConstIntDivSafe (rhs lhsIsMin isSigned : Int) : Int :=
  if rhs = 0 then 0
  else if isSigned = 1 ∧ lhsIsMin = 1 ∧ rhs = -1 then 0
  else 1

def semaDeclRangeClampOk (startDi endDi totalDecls : Int) : Int :=
  if 0 ≤ startDi ∧ startDi ≤ endDi ∧ endDi ≤ totalDecls then 1 else 0

def semaRecordSubobjIdxOk (recId recCount fnId fnCount : Int) : Int :=
  if 0 ≤ recId ∧ recId < recCount ∧ 0 ≤ fnId ∧ fnId < fnCount then 1 else 0

def irMemAlignEffective (explicitAlign naturalAlign : Int) : Int :=
  if explicitAlign = 1 ∨ explicitAlign = 2 ∨ explicitAlign = 4 ∨ explicitAlign = 8 then explicitAlign
  else naturalAlign

def irBlockLastInstInBounds (lastId instCount : Int) : Int :=
  if 0 ≤ lastId ∧ lastId < instCount then 1 else 0

def irSwitchRangeSpanOk (loV hiV maxSpan : Int) : Int :=
  if hiV ≥ loV ∧ hiV - loV ≤ maxSpan then 1 else 0

def cmdCarvePipelineExitOk (diagErrors irErrors emitOk : Int) : Int :=
  if diagErrors = 0 ∧ irErrors = 0 ∧ emitOk = 1 then 0 else 1

-- 16.1 Preprocessor (`preproc/`)
theorem pp_expr_depth_allowed_iff (depth maxDepth : Int) :
    ppExprDepthAllowed depth maxDepth = 1 ↔ depth < maxDepth := by
  unfold ppExprDepthAllowed; split <;> omega

theorem pp_expr_depth_zero_always_allowed (maxDepth : Int) (hm : 1 ≤ maxDepth) :
    ppExprDepthAllowed 0 maxDepth = 1 := by
  unfold ppExprDepthAllowed; split <;> omega

theorem pp_expr_depth_at_limit_rejected (maxDepth : Int) :
    ppExprDepthAllowed maxDepth maxDepth = 0 := by
  unfold ppExprDepthAllowed; split <;> omega

theorem pp_expr_depth_monotone_limit (d m1 m2 : Int) (hle : m1 ≤ m2)
    (h : ppExprDepthAllowed d m1 = 1) : ppExprDepthAllowed d m2 = 1 := by
  unfold ppExprDepthAllowed at *; split at h <;> split <;> omega

theorem pp_expr_depth_antitone_depth (d1 d2 m : Int) (hle : d1 ≤ d2)
    (h : ppExprDepthAllowed d2 m = 1) : ppExprDepthAllowed d1 m = 1 := by
  unfold ppExprDepthAllowed at *; split at h <;> split <;> omega

theorem pp_u64_split_shift_valid_iff (shift width : Int) :
    ppU64SplitShiftValid shift width = 1 ↔ (0 ≤ shift ∧ shift < width) := by
  unfold ppU64SplitShiftValid; split <;> omega

theorem pp_u64_split_shift_neg_rejected (shift width : Int) (hneg : shift < 0) :
    ppU64SplitShiftValid shift width = 0 := by
  unfold ppU64SplitShiftValid; split <;> omega

theorem pp_u64_split_shift_ge_width_rejected (shift width : Int) (hge : width ≤ shift) :
    ppU64SplitShiftValid shift width = 0 := by
  unfold ppU64SplitShiftValid; split <;> omega

theorem pp_u64_split_shift_monotone_width (shift w1 w2 : Int) (hle : w1 ≤ w2)
    (h : ppU64SplitShiftValid shift w1 = 1) : ppU64SplitShiftValid shift w2 = 1 := by
  unfold ppU64SplitShiftValid at *; split at h <;> split <;> omega

theorem pp_u64_split_shift_zero_valid (width : Int) (hw : 1 ≤ width) :
    ppU64SplitShiftValid 0 width = 1 := by
  unfold ppU64SplitShiftValid; split <;> omega

theorem pp_signed_div_safe_iff (rhs lhsIsMin isUnsigned : Int) :
    ppSignedDivSafe rhs lhsIsMin isUnsigned = 1 ↔
      (rhs ≠ 0 ∧ ¬(isUnsigned = 0 ∧ lhsIsMin = 1 ∧ rhs = -1)) := by
  unfold ppSignedDivSafe
  split
  · constructor <;> intro h <;> omega
  · split
    · rename_i h1 h2; exact ⟨fun h => by omega, fun h => absurd h2 h.2⟩
    · rename_i h1 h2; exact ⟨fun _ => ⟨h1, h2⟩, fun _ => rfl⟩

theorem pp_signed_div_zero_always_rejected (lhsIsMin isUnsigned : Int) :
    ppSignedDivSafe 0 lhsIsMin isUnsigned = 0 := by
  simp [ppSignedDivSafe]

theorem pp_signed_div_min_neg_one_rejected :
    ppSignedDivSafe (-1) 1 0 = 0 := by
  decide

theorem pp_signed_div_unsigned_nonzero_always_safe (rhs lhsIsMin : Int) (hne : rhs ≠ 0) :
    ppSignedDivSafe rhs lhsIsMin 1 = 1 := by
  unfold ppSignedDivSafe
  repeat (first | omega | split)

theorem pp_signed_div_positive_rhs_always_safe (rhs lhsIsMin isUnsigned : Int) (hpos : 0 < rhs) :
    ppSignedDivSafe rhs lhsIsMin isUnsigned = 1 := by
  unfold ppSignedDivSafe
  repeat (first | omega | split)

theorem pp_u64_radix_step_valid_iff (digit radix : Int) :
    ppU64RadixStepValid digit radix = 1 ↔ (0 ≤ digit ∧ digit < radix) := by
  unfold ppU64RadixStepValid; split <;> omega

theorem pp_u64_radix_step_neg_rejected (digit radix : Int) (hneg : digit < 0) :
    ppU64RadixStepValid digit radix = 0 := by
  unfold ppU64RadixStepValid; split <;> omega

theorem pp_u64_radix_step_ge_radix_rejected (digit radix : Int) (hge : radix ≤ digit) :
    ppU64RadixStepValid digit radix = 0 := by
  unfold ppU64RadixStepValid; split <;> omega

theorem pp_u64_radix_step_monotone_radix (digit r1 r2 : Int) (hle : r1 ≤ r2)
    (h : ppU64RadixStepValid digit r1 = 1) : ppU64RadixStepValid digit r2 = 1 := by
  unfold ppU64RadixStepValid at *; split at h <;> split <;> omega

theorem pp_u64_radix_step_zero_valid (radix : Int) (hr : 2 ≤ radix) :
    ppU64RadixStepValid 0 radix = 1 := by
  unfold ppU64RadixStepValid; split <;> omega

-- 16.2 Frontend (`front/`)
theorem parser_peek_offset_in_bounds_iff (pos delta tokLen : Int) :
    parserPeekOffsetInBounds pos delta tokLen = 1 ↔ pos + delta < tokLen := by
  unfold parserPeekOffsetInBounds; split <;> omega

theorem parser_peek_empty_stream_always_rejected (pos delta : Int) (hp : 0 ≤ pos) (hd : 0 ≤ delta) :
    parserPeekOffsetInBounds pos delta 0 = 0 := by
  unfold parserPeekOffsetInBounds; split <;> omega

theorem parser_peek_monotone_len (pos delta n1 n2 : Int) (hle : n1 ≤ n2)
    (h : parserPeekOffsetInBounds pos delta n1 = 1) : parserPeekOffsetInBounds pos delta n2 = 1 := by
  unfold parserPeekOffsetInBounds at *; split at h <;> split <;> omega

theorem parser_peek_antitone_delta (pos d1 d2 n : Int) (hle : d1 ≤ d2)
    (h : parserPeekOffsetInBounds pos d2 n = 1) : parserPeekOffsetInBounds pos d1 n = 1 := by
  unfold parserPeekOffsetInBounds at *; split at h <;> split <;> omega

theorem parser_peek_zero_delta_iff_pos_lt_len (pos tokLen : Int) :
    parserPeekOffsetInBounds pos 0 tokLen = 1 ↔ pos < tokLen := by
  unfold parserPeekOffsetInBounds; split <;> omega

theorem f64_to_f32_exp_classify_range (exp64 : Int) :
    0 ≤ f64ToF32ExpClassify exp64 ∧ f64ToF32ExpClassify exp64 ≤ 4 := by
  unfold f64ToF32ExpClassify
  repeat (first | omega | split)

theorem f64_to_f32_exp_underflow_iff (exp64 : Int) :
    f64ToF32ExpClassify exp64 = 0 ↔ exp64 < 874 := by
  unfold f64ToF32ExpClassify
  repeat (first | omega | split)

theorem f64_to_f32_exp_subnormal_iff (exp64 : Int) :
    f64ToF32ExpClassify exp64 = 1 ↔ (874 ≤ exp64 ∧ exp64 ≤ 896) := by
  unfold f64ToF32ExpClassify
  repeat (first | omega | split)

theorem f64_to_f32_exp_normal_iff (exp64 : Int) :
    f64ToF32ExpClassify exp64 = 2 ↔ (897 ≤ exp64 ∧ exp64 ≤ 1150) := by
  unfold f64ToF32ExpClassify
  repeat (first | omega | split)

theorem f64_to_f32_exp_monotone (e1 e2 : Int) (h1 : 0 ≤ e1) (h2 : e2 ≤ 2047) (hle : e1 ≤ e2) :
    f64ToF32ExpClassify e1 ≤ f64ToF32ExpClassify e2 := by
  unfold f64ToF32ExpClassify
  repeat (first | omega | split)

theorem f32_round_ties_to_even_iff (guard sticky lsb : Int) :
    f32RoundTiesToEvenInc guard sticky lsb = 1 ↔ (guard = 1 ∧ (sticky = 1 ∨ lsb = 1)) := by
  unfold f32RoundTiesToEvenInc
  split
  · rename_i h; exact ⟨fun _ => h, fun _ => rfl⟩
  · rename_i h; exact ⟨fun h1 => by omega, fun h2 => absurd h2 h⟩

theorem f32_round_ties_guard_zero_never_incs (sticky lsb : Int) :
    f32RoundTiesToEvenInc 0 sticky lsb = 0 := by
  unfold f32RoundTiesToEvenInc; split <;> omega

theorem f32_round_ties_exact_half_even_no_inc :
    f32RoundTiesToEvenInc 1 0 0 = 0 := by
  decide

theorem f32_round_ties_exact_half_odd_incs :
    f32RoundTiesToEvenInc 1 0 1 = 1 := by
  decide

theorem f32_round_ties_above_half_always_incs (lsb : Int) :
    f32RoundTiesToEvenInc 1 1 lsb = 1 := by
  unfold f32RoundTiesToEvenInc; split
  · rfl
  · rename_i h; exact absurd ⟨rfl, Or.inl rfl⟩ h

theorem header_field_inputs_neg_size_rejected (size align ea bw : Int) (hneg : size < 0) :
    headerFieldLayoutInputsValid size align ea bw = 0 := by
  unfold headerFieldLayoutInputsValid
  split
  · rfl
  · rename_i h; exact absurd (Or.inl hneg) h

theorem header_field_inputs_bad_explicit_align_rejected (size align ea bw : Int)
    (hbad : ea < 0 ∨ ea > 128) : headerFieldLayoutInputsValid size align ea bw = 0 := by
  unfold headerFieldLayoutInputsValid
  split
  · rfl
  · rename_i h
    cases hbad with
    | inl h1 => exact absurd (Or.inr (Or.inl h1)) h
    | inr h2 => exact absurd (Or.inr (Or.inr (Or.inl h2))) h

theorem header_field_inputs_bad_bitwidth_rejected (size align ea bw : Int)
    (hbad : bw < 0 ∨ bw > 64) : headerFieldLayoutInputsValid size align ea bw = 0 := by
  unfold headerFieldLayoutInputsValid
  split
  · rfl
  · rename_i h
    cases hbad with
    | inl h1 => exact absurd (Or.inr (Or.inr (Or.inr (Or.inl h1)))) h
    | inr h2 => exact absurd (Or.inr (Or.inr (Or.inr (Or.inr h2)))) h

theorem header_field_inputs_non_pow2_align_rejected (size ea bw : Int) :
    headerFieldLayoutInputsValid size 3 ea bw = 0 := by
  unfold headerFieldLayoutInputsValid
  split
  · rfl
  · split <;> omega

theorem header_field_inputs_valid_normal_field (size : Int) (hsz : 0 ≤ size) :
    headerFieldLayoutInputsValid size 8 0 0 = 1 := by
  unfold headerFieldLayoutInputsValid
  split
  · omega
  · split
    · rfl
    · rename_i h; exact absurd (Or.inr (Or.inr (Or.inr (Or.inl rfl)))) h

theorem pcm_cursor_clamp_bounds (cur delta limit : Int) (h0 : 0 ≤ delta) (hle : cur ≤ limit) :
    cur ≤ pcmCursorClampProgress cur delta limit ∧ pcmCursorClampProgress cur delta limit ≤ limit := by
  unfold pcmCursorClampProgress; split <;> omega

theorem pcm_cursor_clamp_strict_progress (cur delta limit : Int) (hd : 0 < delta) (hlt : cur < limit) :
    cur < pcmCursorClampProgress cur delta limit := by
  unfold pcmCursorClampProgress; split <;> omega

theorem pcm_cursor_clamp_idempotent_at_limit (delta limit : Int) (hd : 0 ≤ delta) :
    pcmCursorClampProgress limit delta limit = limit := by
  unfold pcmCursorClampProgress; split <;> omega

theorem pcm_cursor_clamp_monotone_delta (cur d1 d2 limit : Int) (hle : d1 ≤ d2) :
    pcmCursorClampProgress cur d1 limit ≤ pcmCursorClampProgress cur d2 limit := by
  unfold pcmCursorClampProgress; split <;> split <;> omega

theorem pcm_cursor_clamp_zero_delta_fixed (cur limit : Int) (hle : cur ≤ limit) :
    pcmCursorClampProgress cur 0 limit = cur := by
  unfold pcmCursorClampProgress; split <;> omega

theorem pch_parallel_idx_ok_iff (idx lenA lenB : Int) :
    pchParallelTableIdxOk idx lenA lenB = 1 ↔ (0 ≤ idx ∧ idx < lenA ∧ idx < lenB) := by
  unfold pchParallelTableIdxOk; split <;> omega

theorem pch_parallel_idx_symmetric (idx lenA lenB : Int) :
    pchParallelTableIdxOk idx lenA lenB = pchParallelTableIdxOk idx lenB lenA := by
  unfold pchParallelTableIdxOk; split <;> split <;> omega

theorem pch_parallel_idx_neg_rejected (idx lenA lenB : Int) (hneg : idx < 0) :
    pchParallelTableIdxOk idx lenA lenB = 0 := by
  unfold pchParallelTableIdxOk; split <;> omega

theorem pch_parallel_idx_monotone_lens (idx a1 a2 b1 b2 : Int) (ha : a1 ≤ a2) (hb : b1 ≤ b2)
    (h : pchParallelTableIdxOk idx a1 b1 = 1) : pchParallelTableIdxOk idx a2 b2 = 1 := by
  unfold pchParallelTableIdxOk at *; split at h <;> split <;> omega

theorem pch_parallel_idx_empty_rejected (idx lenB : Int) :
    pchParallelTableIdxOk idx 0 lenB = 0 := by
  unfold pchParallelTableIdxOk; split <;> omega

-- 16.3 C Verifier (`verify_c/`)
theorem verify_c_bv_width_supported_iff (bits : Int) :
    verifyCBvWidthSupported bits = 1 ↔ (1 ≤ bits ∧ bits ≤ 128) := by
  unfold verifyCBvWidthSupported; split <;> omega

theorem verify_c_bv_width_zero_rejected :
    verifyCBvWidthSupported 0 = 0 := by
  decide

theorem verify_c_bv_width_over_128_rejected (bits : Int) (hgt : 128 < bits) :
    verifyCBvWidthSupported bits = 0 := by
  unfold verifyCBvWidthSupported; split <;> omega

theorem verify_c_bv_width_std_widths_supported :
    verifyCBvWidthSupported 8 = 1 ∧ verifyCBvWidthSupported 16 = 1 ∧
    verifyCBvWidthSupported 32 = 1 ∧ verifyCBvWidthSupported 64 = 1 ∧
    verifyCBvWidthSupported 128 = 1 := by
  decide

theorem verify_c_bv_width_bitint63_supported :
    verifyCBvWidthSupported 63 = 1 := by
  decide

theorem verify_c_unroll_verdict_range (ubHit boundHit exited : Int) :
    1 ≤ verifyCUnrollVerdictSound ubHit boundHit exited ∧
    verifyCUnrollVerdictSound ubHit boundHit exited ≤ 3 := by
  unfold verifyCUnrollVerdictSound
  repeat (first | omega | split)

theorem verify_c_unroll_verdict_proved_iff (ubHit boundHit exited : Int) :
    verifyCUnrollVerdictSound ubHit boundHit exited = 1 ↔
      (ubHit ≠ 1 ∧ boundHit ≠ 1 ∧ exited = 1) := by
  unfold verifyCUnrollVerdictSound
  repeat (first | omega | split)

theorem verify_c_unroll_verdict_ub_always_refuted (boundHit exited : Int) :
    verifyCUnrollVerdictSound 1 boundHit exited = 2 := by
  simp [verifyCUnrollVerdictSound]

theorem verify_c_unroll_verdict_bound_hit_never_proved (ubHit exited : Int) :
    verifyCUnrollVerdictSound ubHit 1 exited ≠ 1 := by
  unfold verifyCUnrollVerdictSound
  repeat (first | omega | split)

theorem verify_c_unroll_verdict_unexited_fail_closed :
    verifyCUnrollVerdictSound 0 0 0 = 3 := by
  decide

theorem verify_c_contract_slice_access_iff (nonnull off sliceLen : Int) :
    verifyCContractSliceAccessOk nonnull off sliceLen = 1 ↔
      (nonnull = 1 ∧ 0 ≤ off ∧ off < sliceLen) := by
  unfold verifyCContractSliceAccessOk; split <;> omega

theorem verify_c_contract_slice_null_rejected (off sliceLen : Int) :
    verifyCContractSliceAccessOk 0 off sliceLen = 0 := by
  unfold verifyCContractSliceAccessOk; split <;> omega

theorem verify_c_contract_slice_neg_off_rejected (nonnull off sliceLen : Int) (hneg : off < 0) :
    verifyCContractSliceAccessOk nonnull off sliceLen = 0 := by
  unfold verifyCContractSliceAccessOk; split <;> omega

theorem verify_c_contract_slice_oob_rejected (nonnull off sliceLen : Int) (hoob : sliceLen ≤ off) :
    verifyCContractSliceAccessOk nonnull off sliceLen = 0 := by
  unfold verifyCContractSliceAccessOk; split <;> omega

theorem verify_c_contract_slice_monotone_len (nonnull off l1 l2 : Int) (hle : l1 ≤ l2)
    (h : verifyCContractSliceAccessOk nonnull off l1 = 1) :
    verifyCContractSliceAccessOk nonnull off l2 = 1 := by
  unfold verifyCContractSliceAccessOk at *; split at h <;> split <;> omega

-- 16.4 Kova Backend (`backend/kova/`)
theorem kova_kbc_stream_append_safe_iff (curLen addBytes maxBytes : Int) :
    kovaKbcStreamAppendSafe curLen addBytes maxBytes = 1 ↔ curLen + addBytes ≤ maxBytes := by
  unfold kovaKbcStreamAppendSafe; split <;> omega

theorem kova_kbc_stream_append_zero_iff_le (curLen maxBytes : Int) :
    kovaKbcStreamAppendSafe curLen 0 maxBytes = 1 ↔ curLen ≤ maxBytes := by
  unfold kovaKbcStreamAppendSafe; split <;> omega

theorem kova_kbc_stream_append_monotone_max (cur add m1 m2 : Int) (hle : m1 ≤ m2)
    (h : kovaKbcStreamAppendSafe cur add m1 = 1) : kovaKbcStreamAppendSafe cur add m2 = 1 := by
  unfold kovaKbcStreamAppendSafe at *; split at h <;> split <;> omega

theorem kova_kbc_stream_append_antitone_add (cur a1 a2 mx : Int) (hle : a1 ≤ a2)
    (h : kovaKbcStreamAppendSafe cur a2 mx = 1) : kovaKbcStreamAppendSafe cur a1 mx = 1 := by
  unfold kovaKbcStreamAppendSafe at *; split at h <;> split <;> omega

theorem kova_kbc_stream_append_overflow_rejected_counterexample :
    kovaKbcStreamAppendSafe 1024 512 1024 = 0 := by
  decide

theorem kova_kbc_v2_trailer_offset_iff (bodyLen trailerLen totalLen : Int) :
    kovaKbcV2TrailerOffsetOk bodyLen trailerLen totalLen = 1 ↔ bodyLen + trailerLen = totalLen := by
  unfold kovaKbcV2TrailerOffsetOk; split <;> omega

theorem kova_kbc_v2_trailer_zero_eq_body (bodyLen : Int) :
    kovaKbcV2TrailerOffsetOk bodyLen 0 bodyLen = 1 := by
  unfold kovaKbcV2TrailerOffsetOk; split <;> omega

theorem kova_kbc_v2_trailer_short_total_rejected (bodyLen trailerLen totalLen : Int)
    (ht : 0 ≤ trailerLen) (hlt : totalLen < bodyLen) :
    kovaKbcV2TrailerOffsetOk bodyLen trailerLen totalLen = 0 := by
  unfold kovaKbcV2TrailerOffsetOk; split <;> omega

theorem kova_kbc_v2_trailer_unique_len (bodyLen t1 t2 totalLen : Int)
    (h1 : kovaKbcV2TrailerOffsetOk bodyLen t1 totalLen = 1)
    (h2 : kovaKbcV2TrailerOffsetOk bodyLen t2 totalLen = 1) : t1 = t2 := by
  unfold kovaKbcV2TrailerOffsetOk at *; split at h1 <;> split at h2 <;> omega

theorem kova_kbc_v2_trailer_shift_invariance (bodyLen trailerLen totalLen d : Int) :
    kovaKbcV2TrailerOffsetOk (bodyLen + d) trailerLen (totalLen + d) =
      kovaKbcV2TrailerOffsetOk bodyLen trailerLen totalLen := by
  unfold kovaKbcV2TrailerOffsetOk; split <;> split <;> omega

theorem kova_opt_level_valid_iff (optCode : Int) :
    kovaOptLevelValid optCode = 1 ↔ (0 ≤ optCode ∧ optCode ≤ 5) := by
  unfold kovaOptLevelValid; split <;> omega

theorem kova_opt_level_neg_rejected (optCode : Int) (hneg : optCode < 0) :
    kovaOptLevelValid optCode = 0 := by
  unfold kovaOptLevelValid; split <;> omega

theorem kova_opt_level_gt5_rejected (optCode : Int) (hgt : 5 < optCode) :
    kovaOptLevelValid optCode = 0 := by
  unfold kovaOptLevelValid; split <;> omega

theorem kova_opt_level_o0_to_oz_valid :
    kovaOptLevelValid 0 = 1 ∧ kovaOptLevelValid 1 = 1 ∧ kovaOptLevelValid 2 = 1 ∧
    kovaOptLevelValid 3 = 1 ∧ kovaOptLevelValid 4 = 1 ∧ kovaOptLevelValid 5 = 1 := by
  decide

theorem kova_opt_level_out_of_range_counterexample :
    kovaOptLevelValid (-1) = 0 ∧ kovaOptLevelValid 6 = 0 := by
  decide

-- 16.5 Semantic Analyzer (`sema/`)
theorem sema_mask_extend_width_ok_iff (bitWidth : Int) :
    semaMaskExtendWidthOk bitWidth = 1 ↔ (1 ≤ bitWidth ∧ bitWidth ≤ 64) := by
  unfold semaMaskExtendWidthOk; split <;> omega

theorem sema_mask_extend_zero_rejected :
    semaMaskExtendWidthOk 0 = 0 := by
  decide

theorem sema_mask_extend_neg_rejected (bitWidth : Int) (hneg : bitWidth < 0) :
    semaMaskExtendWidthOk bitWidth = 0 := by
  unfold semaMaskExtendWidthOk; split <;> omega

theorem sema_mask_extend_gt64_rejected (bitWidth : Int) (hgt : 64 < bitWidth) :
    semaMaskExtendWidthOk bitWidth = 0 := by
  unfold semaMaskExtendWidthOk; split <;> omega

theorem sema_mask_extend_shift_nonneg (bitWidth : Int) (h : semaMaskExtendWidthOk bitWidth = 1) :
    0 ≤ bitWidth - 1 ∧ bitWidth - 1 < 64 := by
  unfold semaMaskExtendWidthOk at h; split at h <;> omega

theorem sema_const_int_div_safe_iff (rhs lhsIsMin isSigned : Int) :
    semaConstIntDivSafe rhs lhsIsMin isSigned = 1 ↔
      (rhs ≠ 0 ∧ ¬(isSigned = 1 ∧ lhsIsMin = 1 ∧ rhs = -1)) := by
  unfold semaConstIntDivSafe
  split
  · constructor <;> intro h <;> omega
  · split
    · rename_i h1 h2; exact ⟨fun h => by omega, fun h => absurd h2 h.2⟩
    · rename_i h1 h2; exact ⟨fun _ => ⟨h1, h2⟩, fun _ => rfl⟩

theorem sema_const_int_div_zero_rejected (lhsIsMin isSigned : Int) :
    semaConstIntDivSafe 0 lhsIsMin isSigned = 0 := by
  simp [semaConstIntDivSafe]

theorem sema_const_int_div_min_neg1_signed_rejected :
    semaConstIntDivSafe (-1) 1 1 = 0 := by
  decide

theorem sema_const_int_div_unsigned_nonzero_safe (rhs lhsIsMin : Int) (hne : rhs ≠ 0) :
    semaConstIntDivSafe rhs lhsIsMin 0 = 1 := by
  unfold semaConstIntDivSafe
  repeat (first | omega | split)

theorem sema_const_int_div_matches_pp_signed_div (rhs lhsIsMin : Int) :
    semaConstIntDivSafe rhs lhsIsMin 1 = ppSignedDivSafe rhs lhsIsMin 0 := by
  unfold semaConstIntDivSafe ppSignedDivSafe
  repeat (first | rfl | omega | split)

theorem sema_decl_range_clamp_ok_iff (startDi endDi totalDecls : Int) :
    semaDeclRangeClampOk startDi endDi totalDecls = 1 ↔
      (0 ≤ startDi ∧ startDi ≤ endDi ∧ endDi ≤ totalDecls) := by
  unfold semaDeclRangeClampOk; split <;> omega

theorem sema_decl_range_empty_valid (pos totalDecls : Int) (h0 : 0 ≤ pos) (hle : pos ≤ totalDecls) :
    semaDeclRangeClampOk pos pos totalDecls = 1 := by
  unfold semaDeclRangeClampOk; split <;> omega

theorem sema_decl_range_inverted_rejected (startDi endDi totalDecls : Int) (hinv : endDi < startDi) :
    semaDeclRangeClampOk startDi endDi totalDecls = 0 := by
  unfold semaDeclRangeClampOk; split <;> omega

theorem sema_decl_range_over_total_rejected (startDi endDi totalDecls : Int) (hov : totalDecls < endDi) :
    semaDeclRangeClampOk startDi endDi totalDecls = 0 := by
  unfold semaDeclRangeClampOk; split <;> omega

theorem sema_decl_range_concat_adjacent (a b c totalDecls : Int)
    (h1 : semaDeclRangeClampOk a b totalDecls = 1)
    (h2 : semaDeclRangeClampOk b c totalDecls = 1) :
    semaDeclRangeClampOk a c totalDecls = 1 := by
  unfold semaDeclRangeClampOk at *; split at h1 <;> split at h2 <;> split <;> omega

theorem sema_record_subobj_idx_ok_iff (recId recCount fnId fnCount : Int) :
    semaRecordSubobjIdxOk recId recCount fnId fnCount = 1 ↔
      (0 ≤ recId ∧ recId < recCount ∧ 0 ≤ fnId ∧ fnId < fnCount) := by
  unfold semaRecordSubobjIdxOk; split <;> omega

theorem sema_record_subobj_oob_rec_rejected (recId recCount fnId fnCount : Int)
    (hoob : recId < 0 ∨ recCount ≤ recId) :
    semaRecordSubobjIdxOk recId recCount fnId fnCount = 0 := by
  unfold semaRecordSubobjIdxOk; split <;> omega

theorem sema_record_subobj_oob_fn_rejected (recId recCount fnId fnCount : Int)
    (hoob : fnId < 0 ∨ fnCount ≤ fnId) :
    semaRecordSubobjIdxOk recId recCount fnId fnCount = 0 := by
  unfold semaRecordSubobjIdxOk; split <;> omega

theorem sema_record_subobj_empty_table_rejected (recId fnId fnCount : Int) :
    semaRecordSubobjIdxOk recId 0 fnId fnCount = 0 := by
  unfold semaRecordSubobjIdxOk; split <;> omega

theorem sema_record_subobj_monotone_counts (recId r1 r2 fnId f1 f2 : Int)
    (hr : r1 ≤ r2) (hf : f1 ≤ f2)
    (h : semaRecordSubobjIdxOk recId r1 fnId f1 = 1) :
    semaRecordSubobjIdxOk recId r2 fnId f2 = 1 := by
  unfold semaRecordSubobjIdxOk at *; split at h <;> split <;> omega

-- 16.6 Carve IR (`ir/`) & CLI Driver (`cmd/carve/`)
theorem ir_mem_align_effective_bounds (explicitAlign naturalAlign : Int)
    (hn1 : 1 ≤ naturalAlign) (hn8 : naturalAlign ≤ 8) :
    1 ≤ irMemAlignEffective explicitAlign naturalAlign ∧
    irMemAlignEffective explicitAlign naturalAlign ≤ 8 := by
  unfold irMemAlignEffective; split <;> omega

theorem ir_mem_align_effective_valid_explicit (explicitAlign naturalAlign : Int)
    (h : explicitAlign = 1 ∨ explicitAlign = 2 ∨ explicitAlign = 4 ∨ explicitAlign = 8) :
    irMemAlignEffective explicitAlign naturalAlign = explicitAlign := by
  unfold irMemAlignEffective; split
  · rfl
  · rename_i hneg; exact absurd h hneg

theorem ir_mem_align_effective_zero_uses_natural (naturalAlign : Int) :
    irMemAlignEffective 0 naturalAlign = naturalAlign := by
  unfold irMemAlignEffective; split <;> omega

theorem ir_mem_align_effective_gt8_uses_natural (explicitAlign naturalAlign : Int) (hgt : 8 < explicitAlign) :
    irMemAlignEffective explicitAlign naturalAlign = naturalAlign := by
  unfold irMemAlignEffective; split <;> omega

theorem ir_mem_align_effective_idempotent (explicitAlign naturalAlign : Int)
    (hn : naturalAlign = 1 ∨ naturalAlign = 2 ∨ naturalAlign = 4 ∨ naturalAlign = 8) :
    irMemAlignEffective (irMemAlignEffective explicitAlign naturalAlign) naturalAlign =
      irMemAlignEffective explicitAlign naturalAlign := by
  unfold irMemAlignEffective
  have _ := hn
  repeat (first | rfl | omega | split)

theorem ir_block_last_inst_in_bounds_iff (lastId instCount : Int) :
    irBlockLastInstInBounds lastId instCount = 1 ↔ (0 ≤ lastId ∧ lastId < instCount) := by
  unfold irBlockLastInstInBounds; split <;> omega

theorem ir_block_last_inst_empty_rejected (lastId : Int) :
    irBlockLastInstInBounds lastId 0 = 0 := by
  unfold irBlockLastInstInBounds; split <;> omega

theorem ir_block_last_inst_neg_rejected (lastId instCount : Int) (hneg : lastId < 0) :
    irBlockLastInstInBounds lastId instCount = 0 := by
  unfold irBlockLastInstInBounds; split <;> omega

theorem ir_block_last_inst_monotone_count (lastId n1 n2 : Int) (hle : n1 ≤ n2)
    (h : irBlockLastInstInBounds lastId n1 = 1) : irBlockLastInstInBounds lastId n2 = 1 := by
  unfold irBlockLastInstInBounds at *; split at h <;> split <;> omega

theorem ir_block_last_inst_tail_valid (instCount : Int) (hpos : 1 ≤ instCount) :
    irBlockLastInstInBounds (instCount - 1) instCount = 1 := by
  unfold irBlockLastInstInBounds; split <;> omega

theorem ir_switch_range_span_ok_iff (loV hiV maxSpan : Int) :
    irSwitchRangeSpanOk loV hiV maxSpan = 1 ↔ (loV ≤ hiV ∧ hiV - loV ≤ maxSpan) := by
  unfold irSwitchRangeSpanOk; split <;> omega

theorem ir_switch_range_inverted_rejected (loV hiV maxSpan : Int) (hinv : hiV < loV) :
    irSwitchRangeSpanOk loV hiV maxSpan = 0 := by
  unfold irSwitchRangeSpanOk; split <;> omega

theorem ir_switch_range_singleton_always_ok (v maxSpan : Int) (hm : 0 ≤ maxSpan) :
    irSwitchRangeSpanOk v v maxSpan = 1 := by
  unfold irSwitchRangeSpanOk; split <;> omega

theorem ir_switch_range_monotone_max_span (loV hiV m1 m2 : Int) (hle : m1 ≤ m2)
    (h : irSwitchRangeSpanOk loV hiV m1 = 1) : irSwitchRangeSpanOk loV hiV m2 = 1 := by
  unfold irSwitchRangeSpanOk at *; split at h <;> split <;> omega

theorem ir_switch_range_translation_invariant (loV hiV maxSpan k : Int) :
    irSwitchRangeSpanOk (loV + k) (hiV + k) maxSpan = irSwitchRangeSpanOk loV hiV maxSpan := by
  unfold irSwitchRangeSpanOk; split <;> split <;> omega

theorem cmd_carve_pipeline_exit_ok_iff (diagErrors irErrors emitOk : Int) :
    cmdCarvePipelineExitOk diagErrors irErrors emitOk = 0 ↔
      (diagErrors = 0 ∧ irErrors = 0 ∧ emitOk = 1) := by
  unfold cmdCarvePipelineExitOk; split <;> omega

theorem cmd_carve_pipeline_diag_err_fails (diagErrors irErrors emitOk : Int) (hd : diagErrors ≠ 0) :
    cmdCarvePipelineExitOk diagErrors irErrors emitOk = 1 := by
  unfold cmdCarvePipelineExitOk; split <;> omega

theorem cmd_carve_pipeline_ir_err_fails (diagErrors irErrors emitOk : Int) (hi : irErrors ≠ 0) :
    cmdCarvePipelineExitOk diagErrors irErrors emitOk = 1 := by
  unfold cmdCarvePipelineExitOk; split <;> omega

theorem cmd_carve_pipeline_emit_err_fails (diagErrors irErrors : Int) :
    cmdCarvePipelineExitOk diagErrors irErrors 0 = 1 := by
  unfold cmdCarvePipelineExitOk; split <;> omega

theorem cmd_carve_pipeline_clean_succeeds :
    cmdCarvePipelineExitOk 0 0 1 = 0 := by
  decide

-- Wave-2 Standard-Axiom Kernel Audit (`propext`, `Classical.choice`, `Quot.sound` ONLY)
#print axioms pp_expr_depth_allowed_iff
#print axioms pp_expr_depth_zero_always_allowed
#print axioms pp_expr_depth_at_limit_rejected
#print axioms pp_expr_depth_monotone_limit
#print axioms pp_expr_depth_antitone_depth
#print axioms pp_u64_split_shift_valid_iff
#print axioms pp_u64_split_shift_neg_rejected
#print axioms pp_u64_split_shift_ge_width_rejected
#print axioms pp_u64_split_shift_monotone_width
#print axioms pp_u64_split_shift_zero_valid
#print axioms pp_signed_div_safe_iff
#print axioms pp_signed_div_zero_always_rejected
#print axioms pp_signed_div_min_neg_one_rejected
#print axioms pp_signed_div_unsigned_nonzero_always_safe
#print axioms pp_signed_div_positive_rhs_always_safe
#print axioms pp_u64_radix_step_valid_iff
#print axioms pp_u64_radix_step_neg_rejected
#print axioms pp_u64_radix_step_ge_radix_rejected
#print axioms pp_u64_radix_step_monotone_radix
#print axioms pp_u64_radix_step_zero_valid
#print axioms parser_peek_offset_in_bounds_iff
#print axioms parser_peek_empty_stream_always_rejected
#print axioms parser_peek_monotone_len
#print axioms parser_peek_antitone_delta
#print axioms parser_peek_zero_delta_iff_pos_lt_len
#print axioms f64_to_f32_exp_classify_range
#print axioms f64_to_f32_exp_underflow_iff
#print axioms f64_to_f32_exp_subnormal_iff
#print axioms f64_to_f32_exp_normal_iff
#print axioms f64_to_f32_exp_monotone
#print axioms f32_round_ties_to_even_iff
#print axioms f32_round_ties_guard_zero_never_incs
#print axioms f32_round_ties_exact_half_even_no_inc
#print axioms f32_round_ties_exact_half_odd_incs
#print axioms f32_round_ties_above_half_always_incs
#print axioms header_field_inputs_neg_size_rejected
#print axioms header_field_inputs_bad_explicit_align_rejected
#print axioms header_field_inputs_bad_bitwidth_rejected
#print axioms header_field_inputs_non_pow2_align_rejected
#print axioms header_field_inputs_valid_normal_field
#print axioms pcm_cursor_clamp_bounds
#print axioms pcm_cursor_clamp_strict_progress
#print axioms pcm_cursor_clamp_idempotent_at_limit
#print axioms pcm_cursor_clamp_monotone_delta
#print axioms pcm_cursor_clamp_zero_delta_fixed
#print axioms pch_parallel_idx_ok_iff
#print axioms pch_parallel_idx_symmetric
#print axioms pch_parallel_idx_neg_rejected
#print axioms pch_parallel_idx_monotone_lens
#print axioms pch_parallel_idx_empty_rejected
#print axioms verify_c_bv_width_supported_iff
#print axioms verify_c_bv_width_zero_rejected
#print axioms verify_c_bv_width_over_128_rejected
#print axioms verify_c_bv_width_std_widths_supported
#print axioms verify_c_bv_width_bitint63_supported
#print axioms verify_c_unroll_verdict_range
#print axioms verify_c_unroll_verdict_proved_iff
#print axioms verify_c_unroll_verdict_ub_always_refuted
#print axioms verify_c_unroll_verdict_bound_hit_never_proved
#print axioms verify_c_unroll_verdict_unexited_fail_closed
#print axioms verify_c_contract_slice_access_iff
#print axioms verify_c_contract_slice_null_rejected
#print axioms verify_c_contract_slice_neg_off_rejected
#print axioms verify_c_contract_slice_oob_rejected
#print axioms verify_c_contract_slice_monotone_len
#print axioms kova_kbc_stream_append_safe_iff
#print axioms kova_kbc_stream_append_zero_iff_le
#print axioms kova_kbc_stream_append_monotone_max
#print axioms kova_kbc_stream_append_antitone_add
#print axioms kova_kbc_stream_append_overflow_rejected_counterexample
#print axioms kova_kbc_v2_trailer_offset_iff
#print axioms kova_kbc_v2_trailer_zero_eq_body
#print axioms kova_kbc_v2_trailer_short_total_rejected
#print axioms kova_kbc_v2_trailer_unique_len
#print axioms kova_kbc_v2_trailer_shift_invariance
#print axioms kova_opt_level_valid_iff
#print axioms kova_opt_level_neg_rejected
#print axioms kova_opt_level_gt5_rejected
#print axioms kova_opt_level_o0_to_oz_valid
#print axioms kova_opt_level_out_of_range_counterexample
#print axioms sema_mask_extend_width_ok_iff
#print axioms sema_mask_extend_zero_rejected
#print axioms sema_mask_extend_neg_rejected
#print axioms sema_mask_extend_gt64_rejected
#print axioms sema_mask_extend_shift_nonneg
#print axioms sema_const_int_div_safe_iff
#print axioms sema_const_int_div_zero_rejected
#print axioms sema_const_int_div_min_neg1_signed_rejected
#print axioms sema_const_int_div_unsigned_nonzero_safe
#print axioms sema_const_int_div_matches_pp_signed_div
#print axioms sema_decl_range_clamp_ok_iff
#print axioms sema_decl_range_empty_valid
#print axioms sema_decl_range_inverted_rejected
#print axioms sema_decl_range_over_total_rejected
#print axioms sema_decl_range_concat_adjacent
#print axioms sema_record_subobj_idx_ok_iff
#print axioms sema_record_subobj_oob_rec_rejected
#print axioms sema_record_subobj_oob_fn_rejected
#print axioms sema_record_subobj_empty_table_rejected
#print axioms sema_record_subobj_monotone_counts
#print axioms ir_mem_align_effective_bounds
#print axioms ir_mem_align_effective_valid_explicit
#print axioms ir_mem_align_effective_zero_uses_natural
#print axioms ir_mem_align_effective_gt8_uses_natural
#print axioms ir_mem_align_effective_idempotent
#print axioms ir_block_last_inst_in_bounds_iff
#print axioms ir_block_last_inst_empty_rejected
#print axioms ir_block_last_inst_neg_rejected
#print axioms ir_block_last_inst_monotone_count
#print axioms ir_block_last_inst_tail_valid
#print axioms ir_switch_range_span_ok_iff
#print axioms ir_switch_range_inverted_rejected
#print axioms ir_switch_range_singleton_always_ok
#print axioms ir_switch_range_monotone_max_span
#print axioms ir_switch_range_translation_invariant
#print axioms cmd_carve_pipeline_exit_ok_iff
#print axioms cmd_carve_pipeline_diag_err_fails
#print axioms cmd_carve_pipeline_ir_err_fails
#print axioms cmd_carve_pipeline_emit_err_fails
#print axioms cmd_carve_pipeline_clean_succeeds

end CarveWave2Metatheory
