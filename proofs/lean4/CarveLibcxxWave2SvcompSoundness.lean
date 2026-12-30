/-
  proofs/lean4/CarveLibcxxWave2SvcompSoundness.lean — Zero-`sorry` Lean 4.36.0 Metatheory Proofs
  for Carve Upstream LLVM 23.1.7 `libc++` Wave 2 (C++20/23 Coroutines, Sync, Filesystem, ABI/Sema)
  & SV-COMP 2027 Verifier Lattice / Memory / Pointer / Overflow / Witness Soundness (`carve#36`)

  Machine-checks all 24 production `@verify.checkfree` + `@verify.lean` decision kernels from
  `spec/carve_libcxx_svcomp_spec.taut` plus constructive state-machine & algebraic soundness theorems
  and 10 Red-Formal negative controls:
    1. C++20/23 Coroutine Frame ABI & Builtins (`__builtin_coro_{done,resume,destroy,promise,noop}`):
       - Over-aligned `promise_type` alignment (`align_up(hdr_sz, max(8, align))`), exact roundtrip
         inverse of `__builtin_coro_promise(addr, align, false/true)`, and `noop_coroutine` non-termination.
    2. Upstream `libc++` Wave 2 ABI & Sema Invariants (`<barrier>`, `<stop_token>`, `<fstream>`,
       `<filesystem>`, `<string>`, `<expected>`, `<format>`, `<source_location>`):
       - ISO C++ `[dcl.typedef]/9` & Itanium ABI §5.1.5 first-typedef linkage naming (`__mbstate_t`),
         standalone incomplete forward-declared classes (`__barrier_algorithm_base`), CTAD lambda
         closure idempotency, constructor member-initializer ODR propagation, ISO C++ `[temp.deduct.type]/2`
         deduction-conflict SFINAE rejection, multi-hop local-typedef scope expansion (`_String::__alloc_traits`),
         local/global lvalue precedence over enumerators (`__error`), and `std::source_location::__impl` ABI.
    3. SV-COMP 2027 Formal Verifier Soundness (`ReachSafety`, `NoOverflows`, `MemSafety`):
       - Complete 7-value verdict lattice (`TRUE`, `FALSE(unreach-call|no-overflow|valid-deref|valid-free|valid-memtrack)`,
         `UNKNOWN`) with fail-closed `UNKNOWN` discipline, monotonicity, and full semilattice laws
         (identity, idempotence, commutativity, associativity, `FALSE` dominance, `TRUE` preservation).
       - Concrete heap-cell state machine (`Live` / `Freed` / `Null`) proving sound detection of
         null deref, use-after-free, out-of-bounds, double-free, non-base free, stack free, and memory leaks.
       - Relational pointer provenance, bounded symbolic `malloc`, signed division UB, shift UB,
         fail-closed `do-while` unrolling, Witness YAML 2.0 / GraphML 1.0 emission, and SHA-256 integrity.
    4. Ten constructive Red-Formal negative controls refuting naive baseline shortcuts.

  Pure Lean 4.36.0 standard library (zero Mathlib, zero `sorry`, zero `admit`, zero custom `axiom`,
  zero `native_decide`; axioms strictly within `[propext, Classical.choice, Quot.sound]`).
-/

namespace CarveLibcxxWave2SvcompSoundness

-- ============================================================================
-- 1. Production Kernel Definitions (1:1 mirror of `spec/carve_libcxx_svcomp_spec.taut`)
-- ============================================================================

def coroPromiseOffset (hdrSz promiseAlign : Int) : Int :=
  if promiseAlign ≤ 8 then
    let r := hdrSz % 8
    if r = 0 then hdrSz else hdrSz + (8 - r)
  else if promiseAlign ≤ 16 then
    let r := hdrSz % 16
    if r = 0 then hdrSz else hdrSz + (16 - r)
  else if promiseAlign ≤ 32 then
    let r := hdrSz % 32
    if r = 0 then hdrSz else hdrSz + (32 - r)
  else
    let r := hdrSz % 64
    if r = 0 then hdrSz else hdrSz + (64 - r)

def coroPromiseAddrDelta (hdrSz promiseAlign fromPromise : Int) : Int :=
  let off := coroPromiseOffset hdrSz promiseAlign
  if fromPromise = 1 then -off else off

def coroNoopStateDone (isNoop stateIdx : Int) : Int :=
  if isNoop = 1 then 0
  else if stateIdx < 0 then 1
  else 0

def cxxAnonTypedefLinkageAssign (isAnonRec alreadyNamed hasTypedefName : Int) : Int :=
  if isAnonRec = 1 ∧ alreadyNamed = 0 ∧ hasTypedefName = 1 then 1 else 0

def cxxForwardDeclEmitsRecord (isCxx hasBody hasTag isTplSpec : Int) : Int :=
  if isCxx = 1 ∧ hasBody = 0 ∧ hasTag = 1 ∧ isTplSpec = 0 then 1 else 0

def cxxLambdaExprReusesClosure (hasCachedRec inSfinaeProbe inUneval : Int) : Int :=
  if hasCachedRec = 1 ∧ inSfinaeProbe = 0 ∧ inUneval = 0 then 1 else 0

def cxxMemberInitCtorMarksOdr (resolvedFid : Int) : Int :=
  if resolvedFid ≥ 0 then 1 else 0

def cxxTplDeductConflictRejects (alreadyBound typesEqual inSfinae : Int) : Int :=
  if alreadyBound = 1 ∧ typesEqual = 0 ∧ inSfinae = 1 then 1 else 0

def cxxLocalTypedefChainEligible (scopesLen firstIsLocalTd : Int) : Int :=
  if scopesLen ≥ 1 ∧ firstIsLocalTd = 1 then 1 else 0

def cxxIdentLvalueLocalShadowsEnum (isLocalVar isGlobalVar isEnumerator : Int) : Int :=
  if isLocalVar = 1 ∨ isGlobalVar = 1 ∨ isEnumerator = 0 then 1 else 0

def cxxSourceLocationImplBytes (ptrSize : Int) : Int :=
  if ptrSize = 4 then 16 else 24

def cxxConstevalAggSourceLocOk (isConsteval isSourceLocCurrent intEvalOk : Int) : Int :=
  if isConsteval = 0 ∨ intEvalOk = 1 ∨ isSourceLocCurrent = 1 then 1 else 0

def svcompMemsafetyVerdictCode
    (propKind hasReach hasOvf hasDeref hasFree hasMemtrack hasUnk : Int) : Int :=
  if propKind = 1 then
    if hasReach = 1 then 1 else if hasUnk = 1 then 6 else 0
  else if propKind = 2 then
    if hasOvf = 1 then 2 else if hasUnk = 1 then 6 else 0
  else if propKind = 3 then
    if hasDeref = 1 then 3 else if hasUnk = 1 then 6 else 0
  else if propKind = 4 then
    if hasDeref = 1 then 3
    else if hasFree = 1 then 4
    else if hasMemtrack = 1 then 5
    else if hasUnk = 1 then 6
    else 0
  else if propKind = 5 then
    if hasFree = 1 then 4 else if hasUnk = 1 then 6 else 0
  else if propKind = 6 then
    if hasMemtrack = 1 then 5 else if hasUnk = 1 then 6 else 0
  else
    if hasReach = 1 then 1
    else if hasOvf = 1 then 2
    else if hasDeref = 1 then 3
    else if hasFree = 1 then 4
    else if hasMemtrack = 1 then 5
    else if hasUnk = 1 then 6
    else 0

def svcompVerdictJoin (v1 v2 : Int) : Int :=
  if v1 = 0 then v2
  else if v2 = 0 then v1
  else if v1 = 6 then v2
  else if v2 = 6 then v1
  else if v1 ≤ v2 then v1
  else v2

def svcompHeapFreeUbKind (isNonnull isHeapTracked alreadyFreed offNonzero : Int) : Int :=
  if isNonnull = 0 then 0
  else if isHeapTracked = 0 then 3
  else if alreadyFreed = 1 then 1
  else if offNonzero = 1 then 2
  else 0

def svcompHeapMemleakUb (isNonnull isFreed : Int) : Int :=
  if isNonnull = 1 ∧ isFreed = 0 then 1 else 0

def svcompHeapDerefUbKind (isNonnull isFreed off sliceLen : Int) : Int :=
  if isNonnull = 0 then 1
  else if isFreed = 1 then 2
  else if off < 0 ∨ sliceLen ≤ 0 ∨ off ≥ sliceLen then 3
  else 0

def svcompPtrRelCmpAllowed (sameBase elemTyMatch : Int) : Int :=
  if sameBase = 1 ∧ elemTyMatch = 1 then 1 else 0

def svcompSymMallocCountValid (elemCount remBytes maxElems : Int) : Int :=
  if elemCount > 0 ∧ remBytes = 0 ∧ elemCount ≤ maxElems then 1 else 0

def svcompSignedDivUb (lhs rhs minInt : Int) : Int :=
  if rhs = 0 ∨ (lhs = minInt ∧ rhs = -1) then 1 else 0

def svcompShiftUb (lhs rhs width isSigned isLeft wrapv : Int) : Int :=
  if rhs < 0 ∨ rhs ≥ width ∨ (isSigned = 1 ∧ isLeft = 1 ∧ wrapv = 0 ∧ lhs < 0) then 1 else 0

def svcompDowhileUnrollVerdict (ubSat boundSat : Int) : Int :=
  if ubSat = 1 then 1
  else if boundSat = 1 then 2
  else 0

def svcompWitnessEmitMode (verdictCode isGraphml : Int) : Int :=
  if verdictCode = 6 then 0
  else if verdictCode = 0 then
    if isGraphml = 1 then 3 else 1
  else if isGraphml = 1 then 4
  else 2

def svcompWitnessSha256Integrity (srcHexLen witHexLen hashMatches : Int) : Int :=
  if srcHexLen = 64 ∧ witHexLen = 64 ∧ hashMatches = 1 then 1 else 0

-- ============================================================================
-- 2. Part A Theorems — C++20/23 Coroutines, Sync, Filesystem, ABI & Sema
-- ============================================================================

theorem coro_promise_offset_aligned_and_ge_hdr (hdrSz promiseAlign : Int)
    (_hh : 12 ≤ hdrSz ∧ hdrSz ≤ 64) (_ha : 1 ≤ promiseAlign ∧ promiseAlign ≤ 64) :
    let off := coroPromiseOffset hdrSz promiseAlign
    off ≥ hdrSz ∧ off ≤ hdrSz + 64 ∧
    (promiseAlign ≤ 8 → off % 8 = 0) ∧
    (promiseAlign = 16 → off % 16 = 0) ∧
    (promiseAlign = 32 → off % 32 = 0) ∧
    (promiseAlign = 64 → off % 64 = 0) := by
  dsimp [coroPromiseOffset]
  split
  · split <;> omega
  · split
    · split <;> omega
    · split
      · split <;> omega
      · split <;> omega

theorem coro_promise_offset_lp64_standard :
    coroPromiseOffset 24 8 = 24 ∧ coroPromiseOffset 24 4 = 24 ∧ coroPromiseOffset 24 1 = 24 := by
  decide

theorem coro_promise_offset_lp64_overaligned :
    coroPromiseOffset 24 16 = 32 ∧ coroPromiseOffset 24 32 = 32 ∧ coroPromiseOffset 24 64 = 64 := by
  decide

theorem coro_promise_addr_delta_inverse (hdrSz promiseAlign addr : Int) :
    (addr + coroPromiseAddrDelta hdrSz promiseAlign 0) + coroPromiseAddrDelta hdrSz promiseAlign 1 = addr ∧
    (addr + coroPromiseAddrDelta hdrSz promiseAlign 1) + coroPromiseAddrDelta hdrSz promiseAlign 0 = addr := by
  dsimp [coroPromiseAddrDelta]
  omega

theorem coro_promise_addr_delta_signs (hdrSz promiseAlign : Int)
    (hh : 12 ≤ hdrSz ∧ hdrSz ≤ 64) (ha : 1 ≤ promiseAlign ∧ promiseAlign ≤ 64) :
    coroPromiseAddrDelta hdrSz promiseAlign 0 ≥ hdrSz ∧
    coroPromiseAddrDelta hdrSz promiseAlign 1 ≤ -hdrSz := by
  have hge := (coro_promise_offset_aligned_and_ge_hdr hdrSz promiseAlign hh ha).1
  dsimp [coroPromiseAddrDelta]
  omega

theorem coro_noop_state_done_spec (isNoop stateIdx : Int)
    (hn : isNoop = 0 ∨ isNoop = 1) :
    (isNoop = 1 → coroNoopStateDone isNoop stateIdx = 0) ∧
    (isNoop = 0 → (coroNoopStateDone isNoop stateIdx = 1 ↔ stateIdx < 0)) := by
  dsimp [coroNoopStateDone]
  rcases hn with rfl | rfl
  · constructor
    · intro h; omega
    · intro _; split <;> omega
  · constructor
    · intro _; rfl
    · intro h; omega

theorem cxx_anon_typedef_linkage_assign_iff (isAnonRec alreadyNamed hasTypedefName : Int) :
    cxxAnonTypedefLinkageAssign isAnonRec alreadyNamed hasTypedefName = 1 ↔
      (isAnonRec = 1 ∧ alreadyNamed = 0 ∧ hasTypedefName = 1) := by
  dsimp [cxxAnonTypedefLinkageAssign]
  split <;> simp_all

/-- Constructive model of chained typedefs on an anonymous Darwin union (`__mbstate_t` -> `__darwin_mbstate_t` -> `mbstate_t`):
    only the FIRST typedef assigns the linkage name; all downstream aliases preserve `__mbstate_t`! -/
structure AnonRecNameState where
  name : String
  isAnon : Bool
  namedByTypedef : Bool
  deriving Repr, DecidableEq

def applyTypedefLinkage (st : AnonRecNameState) (tdName : String) : AnonRecNameState :=
  let assign := cxxAnonTypedefLinkageAssign
    (if st.isAnon then 1 else 0)
    (if st.namedByTypedef then 1 else 0)
    (if tdName ≠ "" then 1 else 0)
  if assign = 1 then
    { name := tdName, isAnon := false, namedByTypedef := true }
  else
    st

theorem darwin_mbstate_typedef_chain_preserves_first_linkage_name :
    let s0 : AnonRecNameState := { name := "__anon_rec_0", isAnon := true, namedByTypedef := false }
    let s1 := applyTypedefLinkage s0 "__mbstate_t"
    let s2 := applyTypedefLinkage s1 "__darwin_mbstate_t"
    let s3 := applyTypedefLinkage s2 "mbstate_t"
    s1.name = "__mbstate_t" ∧ s2.name = "__mbstate_t" ∧ s3.name = "__mbstate_t" := by
  decide

theorem typedef_chain_never_overwrites_named_record (st : AnonRecNameState) (td : String)
    (h : st.isAnon = false ∨ st.namedByTypedef = true) :
    (applyTypedefLinkage st td).name = st.name := by
  dsimp [applyTypedefLinkage, cxxAnonTypedefLinkageAssign]
  rcases h with h1 | h2
  · simp [h1]
  · simp [h2]

theorem cxx_forward_decl_emits_record_iff (isCxx hasBody hasTag isTplSpec : Int) :
    cxxForwardDeclEmitsRecord isCxx hasBody hasTag isTplSpec = 1 ↔
      (isCxx = 1 ∧ hasBody = 0 ∧ hasTag = 1 ∧ isTplSpec = 0) := by
  dsimp [cxxForwardDeclEmitsRecord]
  split <;> simp_all

theorem cxx_lambda_expr_reuses_closure_iff (hasCachedRec inSfinaeProbe inUneval : Int) :
    cxxLambdaExprReusesClosure hasCachedRec inSfinaeProbe inUneval = 1 ↔
      (hasCachedRec = 1 ∧ inSfinaeProbe = 0 ∧ inUneval = 0) := by
  dsimp [cxxLambdaExprReusesClosure]
  split <;> simp_all

theorem cxx_lambda_ctad_recheck_yields_same_closure_id (cachedId freshId : Int) :
    let reuse := cxxLambdaExprReusesClosure 1 0 0
    (if reuse = 1 then cachedId else freshId) = cachedId := by
  rfl

theorem cxx_member_init_ctor_marks_odr_iff (resolvedFid : Int) :
    cxxMemberInitCtorMarksOdr resolvedFid = 1 ↔ resolvedFid ≥ 0 := by
  dsimp [cxxMemberInitCtorMarksOdr]
  split <;> omega

theorem cxx_tpl_deduct_conflict_rejects_iff (alreadyBound typesEqual inSfinae : Int) :
    cxxTplDeductConflictRejects alreadyBound typesEqual inSfinae = 1 ↔
      (alreadyBound = 1 ∧ typesEqual = 0 ∧ inSfinae = 1) := by
  dsimp [cxxTplDeductConflictRejects]
  split <;> simp_all

/-- Constructive model of ISO C++ `[temp.deduct.type]/2` parameter deduction across a 2-param template
    (`operator+(_CharT, const basic_string<_CharT, ...>&)`): conflicting bindings MUST fail SFINAE! -/
def deduceTwoArgs (t1 t2 : Nat) : Option Nat :=
  let conflict := cxxTplDeductConflictRejects 1 (if t1 = t2 then 1 else 0) 1
  if conflict = 1 then none else some t1

theorem deduce_two_args_sound (t1 t2 : Nat) :
    (deduceTwoArgs t1 t2 = some t1 ↔ t1 = t2) ∧
    (t1 ≠ t2 → deduceTwoArgs t1 t2 = none) := by
  dsimp [deduceTwoArgs, cxxTplDeductConflictRejects]
  by_cases h : t1 = t2
  · simp [h]
  · simp [h]

theorem cxx_local_typedef_chain_eligible_iff (scopesLen firstIsLocalTd : Int) :
    cxxLocalTypedefChainEligible scopesLen firstIsLocalTd = 1 ↔
      (scopesLen ≥ 1 ∧ firstIsLocalTd = 1) := by
  dsimp [cxxLocalTypedefChainEligible]
  split <;> simp_all

theorem cxx_local_typedef_chain_supports_two_hop_alloc_traits :
    cxxLocalTypedefChainEligible 2 1 = 1 ∧ cxxLocalTypedefChainEligible 3 1 = 1 ∧
    cxxLocalTypedefChainEligible 0 1 = 0 := by
  decide

theorem cxx_ident_lvalue_local_shadows_enum_iff (isLocalVar isGlobalVar isEnumerator : Int)
    (hl : isLocalVar = 0 ∨ isLocalVar = 1)
    (hg : isGlobalVar = 0 ∨ isGlobalVar = 1)
    (he : isEnumerator = 0 ∨ isEnumerator = 1) :
    (isLocalVar = 1 → cxxIdentLvalueLocalShadowsEnum isLocalVar isGlobalVar isEnumerator = 1) ∧
    (isGlobalVar = 1 → cxxIdentLvalueLocalShadowsEnum isLocalVar isGlobalVar isEnumerator = 1) ∧
    (cxxIdentLvalueLocalShadowsEnum isLocalVar isGlobalVar isEnumerator = 0 ↔
      (isLocalVar = 0 ∧ isGlobalVar = 0 ∧ isEnumerator = 1)) := by
  rcases hl with rfl | rfl <;> rcases hg with rfl | rfl <;> rcases he with rfl | rfl <;> decide

theorem cxx_source_location_impl_bytes_exact (ptrSize : Int)
    (hp : ptrSize = 4 ∨ ptrSize = 8) :
    cxxSourceLocationImplBytes ptrSize = 2 * ptrSize + 8 ∧
    cxxSourceLocationImplBytes ptrSize % ptrSize = 0 := by
  dsimp [cxxSourceLocationImplBytes]
  rcases hp with rfl | rfl <;> decide

theorem cxx_consteval_agg_source_loc_ok_iff (isConsteval isSourceLocCurrent intEvalOk : Int)
    (hc : isConsteval = 0 ∨ isConsteval = 1)
    (hs : isSourceLocCurrent = 0 ∨ isSourceLocCurrent = 1)
    (hi : intEvalOk = 0 ∨ intEvalOk = 1) :
    cxxConstevalAggSourceLocOk isConsteval isSourceLocCurrent intEvalOk = 1 ↔
      (isConsteval = 0 ∨ intEvalOk = 1 ∨ isSourceLocCurrent = 1) := by
  dsimp [cxxConstevalAggSourceLocOk]
  rcases hc with rfl | rfl <;> rcases hs with rfl | rfl <;> rcases hi with rfl | rfl <;> decide

-- ============================================================================
-- 3. Part B Theorems — SV-COMP 2027 Verifier Lattice, Memory/Overflow & Witness
-- ============================================================================

theorem svcomp_memsafety_verdict_range
    (pk r o d f m u : Int) :
    0 ≤ svcompMemsafetyVerdictCode pk r o d f m u ∧
    svcompMemsafetyVerdictCode pk r o d f m u ≤ 6 := by
  dsimp [svcompMemsafetyVerdictCode]
  repeat' (split <;> try omega)

/-- Core fail-closed soundness theorem: `TRUE` (`0`) is NEVER emitted if `hasUnk = 1`,
    for ANY property mode `pk`! -/
theorem svcomp_memsafety_verdict_fail_closed
    (pk r o d f m u : Int)
    (hTrue : svcompMemsafetyVerdictCode pk r o d f m u = 0) :
    u ≠ 1 := by
  intro hu
  subst hu
  dsimp [svcompMemsafetyVerdictCode] at hTrue
  repeat' (split at hTrue <;> try omega)

/-- Exact zero-false-positive theorem for `prop_kind = 0` (`all`):
    verdict `TRUE` (`0`) implies ZERO reach_error, ZERO overflow, ZERO deref, ZERO free,
    ZERO memtrack violations AND ZERO unknowns! -/
theorem svcomp_memsafety_all_true_implies_all_clear (r o d f m u : Int)
    (hTrue : svcompMemsafetyVerdictCode 0 r o d f m u = 0) :
    r ≠ 1 ∧ o ≠ 1 ∧ d ≠ 1 ∧ f ≠ 1 ∧ m ≠ 1 ∧ u ≠ 1 := by
  dsimp [svcompMemsafetyVerdictCode] at hTrue
  repeat' (split at hTrue <;> try omega)
  all_goals exact ⟨by assumption, by assumption, by assumption, by assumption, by assumption, by assumption⟩

/-- Exact zero-false-positive theorem for `prop_kind = 4` (`valid-memsafety`):
    verdict `TRUE` (`0`) implies ZERO deref, ZERO free, ZERO memtrack violations AND ZERO unknowns! -/
theorem svcomp_memsafety_prop4_true_implies_mem_clear (r o d f m u : Int)
    (hTrue : svcompMemsafetyVerdictCode 4 r o d f m u = 0) :
    d ≠ 1 ∧ f ≠ 1 ∧ m ≠ 1 ∧ u ≠ 1 := by
  dsimp [svcompMemsafetyVerdictCode] at hTrue
  repeat' (split at hTrue <;> try omega)
  all_goals exact ⟨by assumption, by assumption, by assumption, by assumption⟩

/-- Property-specific counterexample exactness across all 5 SV-COMP violation categories! -/
theorem svcomp_memsafety_prop_counterexample_exact (r o d f m u : Int) :
    svcompMemsafetyVerdictCode 1 1 o d f m u = 1 ∧
    svcompMemsafetyVerdictCode 2 r 1 d f m u = 2 ∧
    svcompMemsafetyVerdictCode 3 r o 1 f m u = 3 ∧
    svcompMemsafetyVerdictCode 5 r o d 1 m u = 4 ∧
    svcompMemsafetyVerdictCode 6 r o d f 1 u = 5 := by
  dsimp [svcompMemsafetyVerdictCode]
  exact ⟨rfl, rfl, rfl, rfl, rfl⟩

/-- `valid-memsafety` (`pk = 4`) exact priority partition: `valid-deref` > `valid-free` > `valid-memtrack` > `UNKNOWN` > `TRUE`. -/
theorem svcomp_memsafety_prop4_priority_exact (r o u : Int) :
    svcompMemsafetyVerdictCode 4 r o 1 1 1 u = 3 ∧
    svcompMemsafetyVerdictCode 4 r o 0 1 1 u = 4 ∧
    svcompMemsafetyVerdictCode 4 r o 0 0 1 u = 5 ∧
    svcompMemsafetyVerdictCode 4 r o 0 0 0 1 = 6 ∧
    svcompMemsafetyVerdictCode 4 r o 0 0 0 0 = 0 := by
  dsimp [svcompMemsafetyVerdictCode]
  exact ⟨rfl, rfl, rfl, rfl, rfl⟩

/-- Monotonicity with respect to `hasUnk`: raising `hasUnk` from `0` to `1` can NEVER turn a non-`TRUE` verdict into `TRUE`! -/
theorem svcomp_memsafety_unk_monotone (pk r o d f m : Int) :
    svcompMemsafetyVerdictCode pk r o d f m 1 ≠ 0 := by
  intro h
  exact svcomp_memsafety_verdict_fail_closed pk r o d f m 1 h rfl

-- Semilattice algebraic laws for `svcompVerdictJoin` over `{0..6}`!

theorem svcomp_verdict_join_range (v1 v2 : Int)
    (h1 : 0 ≤ v1 ∧ v1 ≤ 6) (h2 : 0 ≤ v2 ∧ v2 ≤ 6) :
    0 ≤ svcompVerdictJoin v1 v2 ∧ svcompVerdictJoin v1 v2 ≤ 6 := by
  dsimp [svcompVerdictJoin]
  repeat' (split <;> try omega)

theorem svcomp_verdict_join_identity (v : Int) :
    svcompVerdictJoin 0 v = v ∧ svcompVerdictJoin v 0 = v := by
  dsimp [svcompVerdictJoin]
  constructor
  · rfl
  · split <;> omega

theorem svcomp_verdict_join_idempotent (v : Int) :
    svcompVerdictJoin v v = v := by
  dsimp [svcompVerdictJoin]
  repeat' (split <;> try omega)

theorem svcomp_verdict_join_comm (v1 v2 : Int) :
    svcompVerdictJoin v1 v2 = svcompVerdictJoin v2 v1 := by
  dsimp [svcompVerdictJoin]
  repeat' (split <;> try omega)

theorem svcomp_verdict_join_assoc (v1 v2 v3 : Int) :
    svcompVerdictJoin (svcompVerdictJoin v1 v2) v3 =
    svcompVerdictJoin v1 (svcompVerdictJoin v2 v3) := by
  dsimp [svcompVerdictJoin]
  repeat' (split <;> try omega)

theorem svcomp_verdict_join_semilattice (v1 v2 v3 : Int) :
    svcompVerdictJoin 0 v1 = v1 ∧
    svcompVerdictJoin v1 v1 = v1 ∧
    svcompVerdictJoin v1 v2 = svcompVerdictJoin v2 v1 ∧
    svcompVerdictJoin (svcompVerdictJoin v1 v2) v3 =
      svcompVerdictJoin v1 (svcompVerdictJoin v2 v3) ∧
    (svcompVerdictJoin v1 v2 = 0 ↔ (v1 = 0 ∧ v2 = 0)) := by
  refine ⟨(svcomp_verdict_join_identity v1).1,
          svcomp_verdict_join_idempotent v1,
          svcomp_verdict_join_comm v1 v2,
          svcomp_verdict_join_assoc v1 v2 v3,
          ?_⟩
  dsimp [svcompVerdictJoin]
  constructor
  · intro h; repeat' (split at h <;> try omega)
  · rintro ⟨rfl, rfl⟩; rfl

theorem svcomp_verdict_join_false_dominates_unknown (vf : Int) (hf : 1 ≤ vf ∧ vf ≤ 5) :
    svcompVerdictJoin vf 6 = vf ∧ svcompVerdictJoin 6 vf = vf := by
  dsimp [svcompVerdictJoin]
  constructor <;> (repeat' (split <;> try omega))

theorem svcomp_heap_free_ub_kind_sound (isNonnull isHeapTracked alreadyFreed offNonzero : Int)
    (hn : isNonnull = 0 ∨ isNonnull = 1)
    (ht : isHeapTracked = 0 ∨ isHeapTracked = 1)
    (hf : alreadyFreed = 0 ∨ alreadyFreed = 1)
    (ho : offNonzero = 0 ∨ offNonzero = 1) :
    (isNonnull = 0 → svcompHeapFreeUbKind isNonnull isHeapTracked alreadyFreed offNonzero = 0) ∧
    (svcompHeapFreeUbKind isNonnull isHeapTracked alreadyFreed offNonzero = 0 ↔
      (isNonnull = 0 ∨ (isHeapTracked = 1 ∧ alreadyFreed = 0 ∧ offNonzero = 0))) ∧
    (isNonnull = 1 ∧ isHeapTracked = 1 ∧ alreadyFreed = 1 →
      svcompHeapFreeUbKind isNonnull isHeapTracked alreadyFreed offNonzero = 1) ∧
    (isNonnull = 1 ∧ isHeapTracked = 1 ∧ alreadyFreed = 0 ∧ offNonzero = 1 →
      svcompHeapFreeUbKind isNonnull isHeapTracked alreadyFreed offNonzero = 2) ∧
    (isNonnull = 1 ∧ isHeapTracked = 0 →
      svcompHeapFreeUbKind isNonnull isHeapTracked alreadyFreed offNonzero = 3) := by
  dsimp [svcompHeapFreeUbKind]
  rcases hn with rfl | rfl <;> rcases ht with rfl | rfl <;> rcases hf with rfl | rfl <;> rcases ho with rfl | rfl <;> decide

theorem svcomp_heap_memleak_ub_iff (isNonnull isFreed : Int)
    (hn : isNonnull = 0 ∨ isNonnull = 1) (hf : isFreed = 0 ∨ isFreed = 1) :
    svcompHeapMemleakUb isNonnull isFreed = 1 ↔ (isNonnull = 1 ∧ isFreed = 0) := by
  dsimp [svcompHeapMemleakUb]
  rcases hn with rfl | rfl <;> rcases hf with rfl | rfl <;> decide

theorem svcomp_heap_deref_ub_kind_sound (isNonnull isFreed off sliceLen : Int)
    (hn : isNonnull = 0 ∨ isNonnull = 1) (hf : isFreed = 0 ∨ isFreed = 1) :
    (isNonnull = 0 → svcompHeapDerefUbKind isNonnull isFreed off sliceLen = 1) ∧
    (isNonnull = 1 ∧ isFreed = 1 → svcompHeapDerefUbKind isNonnull isFreed off sliceLen = 2) ∧
    (svcompHeapDerefUbKind isNonnull isFreed off sliceLen = 0 ↔
      (isNonnull = 1 ∧ isFreed = 0 ∧ 0 ≤ off ∧ sliceLen > 0 ∧ off < sliceLen)) := by
  dsimp [svcompHeapDerefUbKind]
  rcases hn with rfl | rfl <;> rcases hf with rfl | rfl
  · exact ⟨fun _ => rfl, fun h => by omega, by omega⟩
  · exact ⟨fun _ => rfl, fun h => by omega, by omega⟩
  · refine ⟨fun h => by omega, fun h => by omega, ?_⟩
    split <;> omega
  · exact ⟨fun h => by omega, fun _ => rfl, by omega⟩

/-- Constructive Heap Cell State Machine proving that allocate -> valid write -> free -> exit
    triggers ZERO deref/free/memtrack UB, while skipping free triggers `valid-memtrack`,
    deref after free triggers `valid-deref` (UAF), and double-free triggers `valid-free`! -/
structure HeapCell where
  isHeap : Bool
  nonnull : Bool
  freed : Bool
  cap : Int
  deriving Repr, DecidableEq

def allocCell (nonnull : Bool) (cap : Int) : HeapCell :=
  { isHeap := true, nonnull := nonnull, freed := false, cap := cap }

def derefCellUb (c : HeapCell) (off : Int) : Int :=
  svcompHeapDerefUbKind (if c.nonnull then 1 else 0) (if c.freed then 1 else 0) off c.cap

def freeCellUb (c : HeapCell) (off : Int) : Int :=
  svcompHeapFreeUbKind (if c.nonnull then 1 else 0) (if c.isHeap then 1 else 0)
    (if c.freed then 1 else 0) (if off ≠ 0 then 1 else 0)

def freeCellStep (c : HeapCell) : HeapCell :=
  if c.nonnull then { c with freed := true } else c

def exitLeakUb (c : HeapCell) : Int :=
  svcompHeapMemleakUb (if c.nonnull then 1 else 0) (if c.freed then 1 else 0)

theorem heap_lifecycle_alloc_use_free_exit_safe (cap off : Int) (hcap : cap > 0) (hoff : 0 ≤ off ∧ off < cap) :
    let c0 := allocCell true cap
    let c1 := freeCellStep c0
    derefCellUb c0 off = 0 ∧ freeCellUb c0 0 = 0 ∧ exitLeakUb c1 = 0 := by
  dsimp [allocCell, freeCellStep, derefCellUb, freeCellUb, exitLeakUb,
         svcompHeapDerefUbKind, svcompHeapFreeUbKind, svcompHeapMemleakUb]
  refine ⟨?_, rfl, rfl⟩
  split <;> omega

theorem heap_lifecycle_null_alloc_free_exit_safe (cap : Int) :
    let c0 := allocCell false cap
    freeCellUb c0 0 = 0 ∧ exitLeakUb c0 = 0 := by
  dsimp [allocCell, freeCellUb, exitLeakUb, svcompHeapFreeUbKind, svcompHeapMemleakUb]
  exact ⟨rfl, rfl⟩

theorem heap_lifecycle_uaf_caught (cap off : Int) :
    let c1 := freeCellStep (allocCell true cap)
    derefCellUb c1 off = 2 := by
  rfl

theorem heap_lifecycle_double_free_caught (cap : Int) :
    let c1 := freeCellStep (allocCell true cap)
    freeCellUb c1 0 = 1 := by
  rfl

theorem heap_lifecycle_leak_caught (cap : Int) :
    let c0 := allocCell true cap
    exitLeakUb c0 = 1 := by
  rfl

theorem svcomp_ptr_rel_cmp_allowed_iff (sameBase elemTyMatch : Int) :
    svcompPtrRelCmpAllowed sameBase elemTyMatch = 1 ↔ (sameBase = 1 ∧ elemTyMatch = 1) := by
  dsimp [svcompPtrRelCmpAllowed]
  split <;> simp_all

theorem svcomp_sym_malloc_count_valid_iff (elemCount remBytes maxElems : Int) :
    svcompSymMallocCountValid elemCount remBytes maxElems = 1 ↔
      (elemCount > 0 ∧ remBytes = 0 ∧ elemCount ≤ maxElems) := by
  dsimp [svcompSymMallocCountValid]
  split <;> simp_all

theorem svcomp_sym_malloc_zero_or_neg_rejected (elemCount remBytes maxElems : Int) (h : elemCount ≤ 0 ∨ remBytes ≠ 0) :
    svcompSymMallocCountValid elemCount remBytes maxElems = 0 := by
  dsimp [svcompSymMallocCountValid]
  split <;> omega

theorem svcomp_sym_malloc_div_bridge (totalBytes elemBytes maxElems : Int) (he : elemBytes > 0) :
    svcompSymMallocCountValid (totalBytes / elemBytes) (totalBytes % elemBytes) maxElems = 1 ↔
      (totalBytes > 0 ∧ totalBytes % elemBytes = 0 ∧ totalBytes / elemBytes ≤ maxElems) := by
  rw [svcomp_sym_malloc_count_valid_iff]
  have hdm := Int.mul_ediv_add_emod totalBytes elemBytes
  constructor
  · rintro ⟨hq, hr, hle⟩
    have hmul : elemBytes * (totalBytes / elemBytes) ≥ elemBytes * 1 :=
      Int.mul_le_mul_of_nonneg_left (by omega) (by omega)
    exact ⟨by omega, hr, hle⟩
  · rintro ⟨ht, hr, hle⟩
    have hq_pos : totalBytes / elemBytes > 0 := by
      by_cases h : totalBytes / elemBytes > 0
      · exact h
      · have hle0 : totalBytes / elemBytes ≤ 0 := by omega
        have hmul : elemBytes * (totalBytes / elemBytes) ≤ elemBytes * 0 :=
          Int.mul_le_mul_of_nonneg_left hle0 (by omega)
        omega
    exact ⟨hq_pos, hr, hle⟩

theorem svcomp_signed_div_ub_iff (lhs rhs minInt : Int) :
    svcompSignedDivUb lhs rhs minInt = 1 ↔ (rhs = 0 ∨ (lhs = minInt ∧ rhs = -1)) := by
  dsimp [svcompSignedDivUb]
  split <;> simp_all

theorem svcomp_shift_ub_iff (lhs rhs width isSigned isLeft wrapv : Int) :
    svcompShiftUb lhs rhs width isSigned isLeft wrapv = 1 ↔
      (rhs < 0 ∨ rhs ≥ width ∨ (isSigned = 1 ∧ isLeft = 1 ∧ wrapv = 0 ∧ lhs < 0)) := by
  dsimp [svcompShiftUb]
  split <;> simp_all

theorem svcomp_dowhile_unroll_verdict_sound (ubSat boundSat : Int)
    (hu : ubSat = 0 ∨ ubSat = 1) (hb : boundSat = 0 ∨ boundSat = 1) :
    (ubSat = 1 → svcompDowhileUnrollVerdict ubSat boundSat = 1) ∧
    (ubSat = 0 ∧ boundSat = 1 → svcompDowhileUnrollVerdict ubSat boundSat = 2) ∧
    (svcompDowhileUnrollVerdict ubSat boundSat = 0 ↔ (ubSat = 0 ∧ boundSat = 0)) := by
  dsimp [svcompDowhileUnrollVerdict]
  rcases hu with rfl | rfl <;> rcases hb with rfl | rfl <;> decide

theorem svcomp_witness_emit_mode_sound (verdictCode isGraphml : Int)
    (_hv : 0 ≤ verdictCode ∧ verdictCode ≤ 6) (hg : isGraphml = 0 ∨ isGraphml = 1) :
    (svcompWitnessEmitMode verdictCode isGraphml = 0 ↔ verdictCode = 6) ∧
    (verdictCode = 0 ∧ isGraphml = 0 → svcompWitnessEmitMode verdictCode isGraphml = 1) ∧
    (verdictCode = 0 ∧ isGraphml = 1 → svcompWitnessEmitMode verdictCode isGraphml = 3) ∧
    (1 ≤ verdictCode ∧ verdictCode ≤ 5 ∧ isGraphml = 0 → svcompWitnessEmitMode verdictCode isGraphml = 2) ∧
    (1 ≤ verdictCode ∧ verdictCode ≤ 5 ∧ isGraphml = 1 → svcompWitnessEmitMode verdictCode isGraphml = 4) := by
  dsimp [svcompWitnessEmitMode]
  rcases hg with rfl | rfl
  · refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · by_cases h6 : verdictCode = 6
      · simp [h6]
      · by_cases h0 : verdictCode = 0
        · simp [h0]
        · simp [h6, h0]
    · intro h; simp [h.1]
    · intro h; omega
    · intro h
      have h6 : verdictCode ≠ 6 := by omega
      have h0 : verdictCode ≠ 0 := by omega
      simp [h6, h0]
    · intro h; omega
  · refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · by_cases h6 : verdictCode = 6
      · simp [h6]
      · by_cases h0 : verdictCode = 0
        · simp [h0]
        · simp [h6, h0]
    · intro h; omega
    · intro h; simp [h.1]
    · intro h; omega
    · intro h
      have h6 : verdictCode ≠ 6 := by omega
      have h0 : verdictCode ≠ 0 := by omega
      simp [h6, h0]

theorem svcomp_witness_sha256_integrity_iff (srcHexLen witHexLen hashMatches : Int) :
    svcompWitnessSha256Integrity srcHexLen witHexLen hashMatches = 1 ↔
      (srcHexLen = 64 ∧ witHexLen = 64 ∧ hashMatches = 1) := by
  dsimp [svcompWitnessSha256Integrity]
  split <;> simp_all

-- ============================================================================
-- 4. Ten Constructive Red-Formal Negative Controls (Naive Baseline Refutations)
-- ============================================================================

/-- Red-Formal 1: naive unaligned `promise_off = hdr_sz` (24B) violates `alignas(16)` promise alignment;
    verified `coroPromiseOffset 24 16 = 32` satisfies `32 % 16 = 0`! -/
theorem neg_control_naive_coro_promise_misaligned_16 :
    (24 : Int) % 16 ≠ 0 ∧ coroPromiseOffset 24 16 = 32 ∧ coroPromiseOffset 24 16 % 16 = 0 := by
  decide

/-- Red-Formal 2: naive typedef naming that overwrites already-named records breaks `__mbstate_t` -> `__darwin_mbstate_t`;
    verified `cxxAnonTypedefLinkageAssign 0 1 1 = 0` preserves `__mbstate_t`! -/
theorem neg_control_naive_typedef_overwrites_mbstate :
    let s1 := applyTypedefLinkage { name := "__anon_rec_0", isAnon := true, namedByTypedef := false } "__mbstate_t"
    let s2 := applyTypedefLinkage s1 "__darwin_mbstate_t"
    s2.name = "__mbstate_t" ∧ s2.name ≠ "__darwin_mbstate_t" ∧ cxxAnonTypedefLinkageAssign 0 1 1 = 0 := by
  decide

/-- Red-Formal 3: naive forward-decl skipping drops `class __barrier_algorithm_base;` so `Opaque*` mangles as `Pi`;
    verified `cxxForwardDeclEmitsRecord 1 0 1 0 = 1` emits the incomplete record! -/
theorem neg_control_naive_forward_decl_dropped :
    cxxForwardDeclEmitsRecord 1 0 1 0 = 1 ∧ cxxForwardDeclEmitsRecord 1 1 1 0 = 0 := by
  decide

/-- Red-Formal 4: naive non-idempotent lambda synthesis creates distinct `__carve_lambda_0` vs `__carve_lambda_1`
    on CTAD + var-decl re-check; verified `cxxLambdaExprReusesClosure 1 0 0 = 1` preserves identity! -/
theorem neg_control_naive_ctad_lambda_duplicate_closure :
    cxxLambdaExprReusesClosure 1 0 0 = 1 ∧ cxxLambdaExprReusesClosure 1 1 0 = 0 := by
  decide

/-- Red-Formal 5: naive `is_lvalue_expr` ignoring local variables misclassifies `std::unexpected(_Error&& __error)`
    as an rvalue when `<__format/unicode.h>` defines enumerator `__error`; verified kernel returns `1`! -/
theorem neg_control_naive_lvalue_enum_collision_error_param :
    let naiveLval (isEnum : Int) : Int := if isEnum = 1 then 0 else 1
    naiveLval 1 = 0 ∧ cxxIdentLvalueLocalShadowsEnum 1 0 1 = 1 := by
  decide

/-- Red-Formal 6: naive template deduction keeping first binding ignores `_CharT = const char*` vs `char` conflict
    in `<string>` `operator+`; verified `cxxTplDeductConflictRejects 1 0 1 = 1` rejects via SFINAE! -/
theorem neg_control_naive_deduction_ignores_conflict :
    deduceTwoArgs 1 2 = none ∧ cxxTplDeductConflictRejects 1 0 1 = 1 := by
  decide

/-- Red-Formal 7: naive local-typedef prefix check restricted to `scopes.len() == 1` rejects 2-hop
    `_String::__alloc_traits::select_on_container_copy_construction`; verified kernel returns `1`! -/
theorem neg_control_naive_local_typedef_single_hop_rejects_alloc_traits :
    let naiveLocalTd (n : Int) : Int := if n = 1 then 1 else 0
    naiveLocalTd 2 = 0 ∧ cxxLocalTypedefChainEligible 2 1 = 1 := by
  decide

/-- Red-Formal 8: naive SV-COMP verdict ignoring `hasUnk` unsoundly returns `TRUE` on unbounded loops;
    verified `svcompMemsafetyVerdictCode` returns `6` (`UNKNOWN`) across ALL 7 property modes! -/
theorem neg_control_naive_svcomp_verdict_accepts_unknown :
    svcompMemsafetyVerdictCode 0 0 0 0 0 0 1 = 6 ∧
    svcompMemsafetyVerdictCode 1 0 0 0 0 0 1 = 6 ∧
    svcompMemsafetyVerdictCode 2 0 0 0 0 0 1 = 6 ∧
    svcompMemsafetyVerdictCode 3 0 0 0 0 0 1 = 6 ∧
    svcompMemsafetyVerdictCode 4 0 0 0 0 0 1 = 6 ∧
    svcompMemsafetyVerdictCode 5 0 0 0 0 0 1 = 6 ∧
    svcompMemsafetyVerdictCode 6 0 0 0 0 0 1 = 6 := by
  decide

/-- Red-Formal 9: naive `free(p + 1)` checking only `already_freed` misses interior-pointer free;
    verified `svcompHeapFreeUbKind 1 1 0 1 = 2` catches non-base offset free! -/
theorem neg_control_naive_free_misses_nonbase_offset :
    svcompHeapFreeUbKind 1 1 0 1 = 2 ∧ svcompHeapFreeUbKind 1 0 0 0 = 3 := by
  decide

/-- Red-Formal 10: naive witness emitter emitting on `UNKNOWN` or accepting truncated/tampered SHA-256 digests;
    verified kernels suppress witness (`0`) on `UNKNOWN` and reject any digest length `≠ 64` or mismatch! -/
theorem neg_control_naive_witness_emits_on_unknown_or_bad_sha256 :
    svcompWitnessEmitMode 6 0 = 0 ∧
    svcompWitnessEmitMode 6 1 = 0 ∧
    svcompWitnessSha256Integrity 63 64 1 = 0 ∧
    svcompWitnessSha256Integrity 64 64 0 = 0 := by
  decide

-- ============================================================================
-- 5. Kernel `#print axioms` Audit Manifest (strictly standard axioms ONLY!)
-- ============================================================================

#print axioms coro_promise_offset_aligned_and_ge_hdr
#print axioms coro_promise_offset_lp64_standard
#print axioms coro_promise_offset_lp64_overaligned
#print axioms coro_promise_addr_delta_inverse
#print axioms coro_promise_addr_delta_signs
#print axioms coro_noop_state_done_spec
#print axioms cxx_anon_typedef_linkage_assign_iff
#print axioms darwin_mbstate_typedef_chain_preserves_first_linkage_name
#print axioms typedef_chain_never_overwrites_named_record
#print axioms cxx_forward_decl_emits_record_iff
#print axioms cxx_lambda_expr_reuses_closure_iff
#print axioms cxx_lambda_ctad_recheck_yields_same_closure_id
#print axioms cxx_member_init_ctor_marks_odr_iff
#print axioms cxx_tpl_deduct_conflict_rejects_iff
#print axioms deduce_two_args_sound
#print axioms cxx_local_typedef_chain_eligible_iff
#print axioms cxx_local_typedef_chain_supports_two_hop_alloc_traits
#print axioms cxx_ident_lvalue_local_shadows_enum_iff
#print axioms cxx_source_location_impl_bytes_exact
#print axioms cxx_consteval_agg_source_loc_ok_iff
#print axioms svcomp_memsafety_verdict_range
#print axioms svcomp_memsafety_verdict_fail_closed
#print axioms svcomp_memsafety_all_true_implies_all_clear
#print axioms svcomp_memsafety_prop4_true_implies_mem_clear
#print axioms svcomp_memsafety_prop_counterexample_exact
#print axioms svcomp_memsafety_prop4_priority_exact
#print axioms svcomp_memsafety_unk_monotone
#print axioms svcomp_verdict_join_range
#print axioms svcomp_verdict_join_identity
#print axioms svcomp_verdict_join_idempotent
#print axioms svcomp_verdict_join_comm
#print axioms svcomp_verdict_join_assoc
#print axioms svcomp_verdict_join_semilattice
#print axioms svcomp_verdict_join_false_dominates_unknown
#print axioms svcomp_heap_free_ub_kind_sound
#print axioms svcomp_heap_memleak_ub_iff
#print axioms svcomp_heap_deref_ub_kind_sound
#print axioms heap_lifecycle_alloc_use_free_exit_safe
#print axioms heap_lifecycle_null_alloc_free_exit_safe
#print axioms heap_lifecycle_uaf_caught
#print axioms heap_lifecycle_double_free_caught
#print axioms heap_lifecycle_leak_caught
#print axioms svcomp_ptr_rel_cmp_allowed_iff
#print axioms svcomp_sym_malloc_count_valid_iff
#print axioms svcomp_sym_malloc_zero_or_neg_rejected
#print axioms svcomp_sym_malloc_div_bridge
#print axioms svcomp_signed_div_ub_iff
#print axioms svcomp_shift_ub_iff
#print axioms svcomp_dowhile_unroll_verdict_sound
#print axioms svcomp_witness_emit_mode_sound
#print axioms svcomp_witness_sha256_integrity_iff
#print axioms neg_control_naive_coro_promise_misaligned_16
#print axioms neg_control_naive_typedef_overwrites_mbstate
#print axioms neg_control_naive_forward_decl_dropped
#print axioms neg_control_naive_ctad_lambda_duplicate_closure
#print axioms neg_control_naive_lvalue_enum_collision_error_param
#print axioms neg_control_naive_deduction_ignores_conflict
#print axioms neg_control_naive_local_typedef_single_hop_rejects_alloc_traits
#print axioms neg_control_naive_svcomp_verdict_accepts_unknown
#print axioms neg_control_naive_free_misses_nonbase_offset
#print axioms neg_control_naive_witness_emits_on_unknown_or_bad_sha256

end CarveLibcxxWave2SvcompSoundness
