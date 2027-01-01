/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RepresentationTheory.OfMulAction.Coset.Lift
public import TauCeti.RepresentationTheory.Smooth.CompactSupport
public import TauCeti.Topology.Algebra.Group.CompactOpenSubgroup
public import TauCeti.Topology.Algebra.Group.LocallyConstant.CompactSupport
import TauCeti.Topology.Algebra.Group.LocallyConstant

/-!
# The test function `a ⋆ 1_U` of an element of the group algebra

Let `G` be a topological group, `U` a compact open subgroup of `G` and `R` a semiring. An element
`a = ∑ c_b b` of the group algebra `R[G]` gives the locally constant function with compact support
`a ⋆ 1_U = ∑ c_b 1_{bU}` on `G` (`TauCeti.convIndicator R U hU a`): the convolution of `a`, read as
a finite combination of point masses, with the indicator function of `U`. Its value at `x` is the
sum of the coefficients `c_b` over the `b` in the coset `xU`.

The map `a ↦ a ⋆ 1_U` is how elements of the group algebra are turned into test functions on a
locally profinite group such as the finite adelic points of a reductive group: it is `R`-linear,
intertwines left multiplication on `R[G]` with left translation of functions, is unchanged by right
multiplication by elements of `U`, and its image is exactly the space of test functions invariant
under right translation by `U`. On a topological group with a compact open subgroup, for instance a
locally profinite group, every test function is of the form `a ⋆ 1_U` for some compact open subgroup
`U`.

## Main definitions

* `TauCeti.convIndicator R U hU`: the `R`-linear map `R[G] → C_c^∞(G, R)`, `a ↦ a ⋆ 1_U`.
* `TauCeti.cosetIndicator R U hU`: the map of representations `R[G ⧸ U] → C_c^∞(G, R)` sending
  the coset `gU` to its indicator `1_{gU}`.

## Main results

* `TauCeti.compactlySupportedRep_ofQuotient`: the map from finitely supported functions on `G ⧸ U`
  to test functions on `G` commutes with left translation;
  `TauCeti.compactlySupportedRightRep_ofQuotient`: its values are fixed by right translation by `U`.
* `TauCeti.coe_convIndicator`: `a ⋆ 1_U = ∑ c_b 1_{bU}`.
* `TauCeti.convIndicator_apply`: `(a ⋆ 1_U)(x)` is the sum of the coefficients of `a` over `xU`.
* `TauCeti.convIndicator_single`, `TauCeti.convIndicator_single_apply`: `(c b) ⋆ 1_U` is the
  indicator `1_{bU} • c`.
* `TauCeti.support_convIndicator_subset`: `a ⋆ 1_U` vanishes off `supp(a) U`.
* `TauCeti.convIndicator_single_mul`, `TauCeti.convIndicator_mul`: `(b a) ⋆ 1_U` is the left
  translate of `a ⋆ 1_U` by `b`, so `a ↦ a ⋆ 1_U` is a map of representations from `R[G]` to the
  translation representation `TauCeti.compactlySupportedRep`.
* `TauCeti.convIndicator_mul_single_one_of_mem`: `(a k) ⋆ 1_U = a ⋆ 1_U` for `k ∈ U`.
* `TauCeti.le_stabilizer_convIndicator_one`: `1_U` is invariant under left translation by `U`.
* `TauCeti.cosetIndicator_apply`, `TauCeti.cosetIndicator_injective`: the value of the image of
  `x ∈ R[G ⧸ U]` at `y` is the coefficient of `x` at `yU`, so `R[G ⧸ U]` embeds into the test
  functions.
* `TauCeti.mem_range_convIndicator_iff`: the test functions of the form `a ⋆ 1_U` are those
  invariant under right translation by `U`; `TauCeti.mem_range_cosetIndicator_iff` is the same
  description of the image of `R[G ⧸ U]`.
* `TauCeti.exists_convIndicator_eq`: if `G` has a compact open subgroup, every test function is
  `a ⋆ 1_U` for some compact open subgroup `U` and some `a ∈ R[G]`; for a nonzero test function no
  assumption on `G` is needed (`TauCeti.exists_convIndicator_eq_of_ne_zero`).
  `TauCeti.exists_cosetIndicator_eq` and `TauCeti.exists_cosetIndicator_eq_of_ne_zero` are the same
  statements for `R[G ⧸ U]`.
* `TauCeti.convIndicator_mapDomain_eq_indicator`: if `q` sends each supported `b` into the
  left coset `bK` and into an open subgroup `M`, then cutting `K` to `K ⊓ M` and pushing `a`
  forward along `q` restricts `a ⋆ 1_K` to `M`.

## References

* C. J. Bushnell, G. Henniart, *The local Langlands conjecture for GL(2)*, Grundlehren der
  mathematischen Wissenschaften 335, Springer, 2006, Chapter 1, §4.
* The definition and the left translation law follow `New.convIndicator`,
  `New.convIndicator_single` and `New.convIndicator_single_mul` of the formal shorter proof
  [ShortProof], file `Lib/Adelic/TraceFormula/TestFunction.lean` of `lsernau/grh-lean`.
* `TauCeti.convIndicator_mapDomain_eq_indicator` follows `New.convIndicator_mapDomain_offPlace`
  in `grh/src/Lib/Adelic/TraceFormula/OffPlace.lean` of [ShortProof], `lsernau/grh-lean` at commit
  `72fead102f663d5c7a407964a13dc0cf9d977207` (Apache 2.0).
-/

public section

noncomputable section

open Function LocallyConstant MonoidAlgebra
open scoped Pointwise

namespace TauCeti

variable {R G : Type*} [Group G] [TopologicalSpace G]

section Semiring

variable [IsTopologicalGroup G] [Semiring R]

/-- Left translation by `g` of the test function attached to a finitely supported function on
`G ⧸ U` is translation by `g` on `G ⧸ U`. -/
theorem compactlySupportedRep_ofQuotient {M : Type*} [AddCommMonoid M] [Module R M]
    {U : OpenSubgroup G} (hU : IsCompact (U : Set G)) (g : G) (φ : G ⧸ (U : Subgroup G) →₀ M) :
    compactlySupportedRep R G G M g (compactlySupported.ofQuotient R U hU φ) =
      compactlySupported.ofQuotient R U hU (φ.mapDomain (g • ·)) := by
  ext x
  have h := Finsupp.mapDomain_apply_of_injective (MulAction.injective g) φ
    (g⁻¹ • (x : G ⧸ (U : Subgroup G)))
  rw [smul_inv_smul] at h
  rw [compactlySupportedRep_apply_coe, compactlySupported.ofQuotient_apply,
    compactlySupported.ofQuotient_apply, h, MulAction.Quotient.smul_coe]

/-- The test function attached to a finitely supported function on `G ⧸ U` is fixed by right
translation by `U`. -/
theorem compactlySupportedRightRep_ofQuotient {M : Type*} [AddCommMonoid M] [Module R M]
    {U : OpenSubgroup G} (hU : IsCompact (U : Set G)) {u : G} (hu : u ∈ U)
    (φ : G ⧸ (U : Subgroup G) →₀ M) :
    compactlySupportedRightRep R G M u (compactlySupported.ofQuotient R U hU φ) =
      compactlySupported.ofQuotient R U hU φ :=
  compactlySupported.ext fun x ↦ (compactlySupportedRightRep_apply_coe u _ x).trans <|
    (compactlySupported.mem_range_ofQuotient_iff hU).1 ⟨φ, rfl⟩ u hu x

variable (R) in
/-- **The test function `a ⋆ 1_U`** of an element `a = ∑ c_b b` of the group algebra `R[G]`, for a
compact open subgroup `U`: the locally constant function with compact support `∑ c_b 1_{bU}`
(`TauCeti.coe_convIndicator`), whose value at `x` is the sum of the coefficients of `a` over the
coset `xU`. -/
def convIndicator (U : OpenSubgroup G) (hU : IsCompact (U : Set G)) :
    R[G] →ₗ[R] compactlySupported R G R :=
  compactlySupported.ofQuotient R U hU ∘ₗ
    Finsupp.lmapDomain R R (QuotientGroup.mk : G → G ⧸ (U : Subgroup G)) ∘ₗ
      (coeffLinearEquiv R).toLinearMap

variable {U : OpenSubgroup G} {hU : IsCompact (U : Set G)}

/-- The value of `a ⋆ 1_U` at `x` is the sum of the coefficients of `a` over the coset `xU`: the
coefficient at `xU` of the image of `a` in the finitely supported functions on `G ⧸ U`. -/
theorem convIndicator_apply (a : R[G]) (x : G) :
    (convIndicator R U hU a : LocallyConstant G R) x =
      a.coeff.mapDomain (QuotientGroup.mk : G → G ⧸ (U : Subgroup G)) x := by
  simp [convIndicator]

/-- The test function `a ⋆ 1_U` is invariant under right translation by `U`. -/
theorem convIndicator_apply_mul_of_mem (a : R[G]) (x : G) {u : G} (hu : u ∈ U) :
    (convIndicator R U hU a : LocallyConstant G R) (x * u) =
      (convIndicator R U hU a : LocallyConstant G R) x := by
  rw [convIndicator_apply, convIndicator_apply, QuotientGroup.mk_mul_of_mem x hu]

/-- **`(c b) ⋆ 1_U = 1_{bU} • c`**: the test function of the multiple `c b` of a group element is
`c` on the left coset `bU` and `0` elsewhere. -/
@[simp]
theorem coe_convIndicator_single (b : G) (c : R) :
    ⇑(convIndicator R U hU (single b c) : LocallyConstant G R) =
      (b • (U : Set G)).indicator fun _ ↦ c := by
  classical
  ext x
  have h : (x : G ⧸ (U : Subgroup G)) = b ↔ x ∈ b • (U : Set G) := by
    rw [eq_comm, Set.mem_smul_set_iff_inv_smul_mem, smul_eq_mul, QuotientGroup.eq, SetLike.mem_coe,
      OpenSubgroup.mem_toSubgroup]
  simp only [convIndicator_apply, coeff_single, Finsupp.mapDomain_single, Finsupp.single_apply,
    Set.indicator_apply, h]

/-- The value of `(c b) ⋆ 1_U` at `x` is `c` if `b⁻¹ x ∈ U`, that is if `x ∈ bU`, and `0`
otherwise. -/
theorem convIndicator_single_apply (b : G) (c : R) (x : G) [Decidable (b⁻¹ * x ∈ U)] :
    (convIndicator R U hU (single b c) : LocallyConstant G R) x =
      if b⁻¹ * x ∈ U then c else 0 := by
  classical
  rw [coe_convIndicator_single, Set.indicator_apply]
  exact if_congr (by rw [Set.mem_smul_set_iff_inv_smul_mem, smul_eq_mul, SetLike.mem_coe]) rfl rfl

/-- **The support of `a ⋆ 1_U`** lies in the union `supp(a) U` of the cosets `bU` of the group
elements `b` in the support of `a`. -/
theorem support_convIndicator_subset (a : R[G]) :
    support (convIndicator R U hU a : LocallyConstant G R) ⊆
      (a.coeff.support : Set G) * (U : Set G) := by
  classical
  intro x hx
  rw [mem_support, convIndicator_apply, ← Finsupp.mem_support_iff] at hx
  -- The coset `xU` is the image of some `b` in the support of `a`, and then `x = b (b⁻¹ x)`.
  obtain ⟨b, hb, hbx⟩ := Finset.mem_image.1 (Finsupp.mapDomain_support hx)
  exact Set.mem_mul.2 ⟨b, hb, b⁻¹ * x, QuotientGroup.eq.1 hbx, mul_inv_cancel_left b x⟩

/-- **`a ⋆ 1_U = ∑ c_b 1_{bU}`**: the test function of `a` is the combination, with the coefficients
of `a`, of the indicator functions of the left cosets `bU`. -/
theorem coe_convIndicator (a : R[G]) :
    ⇑(convIndicator R U hU a : LocallyConstant G R) =
      a.coeff.sum fun b c ↦ (b • (U : Set G)).indicator fun _ ↦ c := by
  induction a using MonoidAlgebra.induction_linear with
  | zero => simp
  | add a a' ha ha' =>
    rw [map_add, Submodule.coe_add, FunLike.coe_add, ha, ha', coeff_add,
      Finsupp.sum_add_index' (fun _ ↦ Set.indicator_zero' _) fun _ _ _ ↦ Set.indicator_add' _ _ _]
  | single b c =>
    rw [coe_convIndicator_single, coeff_single,
      Finsupp.sum_single_index (Set.indicator_zero' _)]

/-- **`(c b) ⋆ 1_U` is an indicator.** In a Hausdorff group, the test function of `c b` is the
indicator `1_{bU} • c` of the compact open set `bU`. -/
theorem convIndicator_single [T2Space G] (b : G) (c : R) :
    (convIndicator R U hU (single b c) : LocallyConstant G R) =
      compactOpenIndicator (b • U.toCompactOpens hU) c :=
  LocallyConstant.coe_injective <| by
    rw [coe_convIndicator_single, coe_compactOpenIndicator, TopologicalSpace.CompactOpens.coe_smul,
      OpenSubgroup.coe_toCompactOpens]

/-- **`1 ⋆ 1_U = 1_U`**: the test function of the unit of the group algebra is the indicator
function of `U`. -/
@[simp]
theorem coe_convIndicator_one :
    ⇑(convIndicator R U hU 1 : LocallyConstant G R) = (U : Set G).indicator fun _ ↦ 1 := by
  rw [one_def, coe_convIndicator_single, one_smul]

/-- **Left multiplication is left translation.** The test function of `(c g) a` is `c` times the
left translate of `a ⋆ 1_U` by `g`, the function `x ↦ (a ⋆ 1_U)(g⁻¹ x)`. -/
theorem convIndicator_single_mul (g : G) (c : R) (a : R[G]) :
    convIndicator R U hU (single g c * a) =
      c • compactlySupportedRep R G G R g (convIndicator R U hU a) := by
  induction a using MonoidAlgebra.induction_linear with
  | zero => simp
  | add a a' ha ha' => rw [mul_add, map_add, ha, ha', map_add, map_add, smul_add]
  | single b c' =>
    classical
    ext x
    -- Both sides are `c c'` at the points of `gbU` and `0` elsewhere.
    simp only [single_mul_single, Submodule.coe_smul, FunLike.coe_smul, Pi.smul_apply,
      compactlySupportedRep_apply_coe, coe_convIndicator_single, Set.indicator_apply,
      Set.mem_smul_set_iff_inv_smul_mem, smul_eq_mul, mul_inv_rev, mul_assoc, mul_ite, mul_zero]

/-- The value of the test function of `(c g) a` at `x` is `c (a ⋆ 1_U)(g⁻¹ x)`. -/
@[simp]
theorem convIndicator_single_mul_apply (g : G) (c : R) (a : R[G]) (x : G) :
    (convIndicator R U hU (single g c * a) : LocallyConstant G R) x =
      c * (convIndicator R U hU a : LocallyConstant G R) (g⁻¹ * x) := by
  rw [convIndicator_single_mul, Submodule.coe_smul, FunLike.coe_smul, Pi.smul_apply,
    compactlySupportedRep_apply_coe, smul_eq_mul, smul_eq_mul]

/-- **Right multiplication by elements of `U` does not change the test function**: for `k ∈ U`,
`(a k) ⋆ 1_U = a ⋆ 1_U`, as `bkU = bU`. -/
theorem convIndicator_mul_single_one_of_mem (a : R[G]) {k : G} (hk : k ∈ U) :
    convIndicator R U hU (a * single k 1) = convIndicator R U hU a := by
  induction a using MonoidAlgebra.induction_linear with
  | zero => simp
  | add a a' ha ha' => rw [add_mul, map_add, ha, ha', map_add]
  | single b c =>
    refine Subtype.ext <| LocallyConstant.coe_injective ?_
    rw [single_mul_single, mul_one, coe_convIndicator_single, coe_convIndicator_single,
      ← smul_smul, smul_coe_set hk]

/-- **The image of `a ↦ a ⋆ 1_U`** is the space of test functions invariant under right
translation by `U`. -/
theorem mem_range_convIndicator_iff {f : compactlySupported R G R} :
    f ∈ LinearMap.range (convIndicator R U hU) ↔
      ∀ u ∈ U, ∀ x, (f : LocallyConstant G R) (x * u) = (f : LocallyConstant G R) x := by
  refine ⟨?_, fun hf ↦ ?_⟩
  · rintro ⟨a, rfl⟩ u hu x
    exact convIndicator_apply_mul_of_mem a x hu
  · -- `f` is the test function of a lift to `R[G]` of its finitely supported function on `G ⧸ U`.
    obtain ⟨φ, rfl⟩ := (compactlySupported.mem_range_ofQuotient_iff hU).2 hf
    obtain ⟨a, rfl⟩ := Finsupp.mapDomain_surjective QuotientGroup.mk_surjective φ
    refine ⟨ofCoeff a, compactlySupported.ext fun x ↦ ?_⟩
    rw [convIndicator_apply, compactlySupported.ofQuotient_apply]

/-- Convolution with the indicator of `U ≤ K` vanishes outside `K` if the group-algebra
input is supported on `K`. -/
@[simp]
theorem convIndicator_mapDomain_subtype_apply_of_notMem {K : Subgroup G}
    (hUK : (U : Subgroup G) ≤ K) (a : R[K]) {x : G} (hx : x ∉ K) :
    (convIndicator R U hU (mapDomain ((↑) : K → G) a) : LocallyConstant G R) x = 0 := by
  classical
  by_contra h
  obtain ⟨y, hy, u, hu, rfl⟩ := Set.mem_mul.1 (support_convIndicator_subset _ h)
  obtain ⟨k, _, rfl⟩ := Finset.mem_image.1 (Finsupp.mapDomain_support (by
    simpa only [coeff_mapDomain, Finset.mem_coe, ← Finsupp.mem_support_iff] using hy))
  exact hx (K.mul_mem k.property (hUK hu))

end Semiring

section CommSemiring

variable [IsTopologicalGroup G] [CommSemiring R] {U : OpenSubgroup G} {hU : IsCompact (U : Set G)}

/-- **`a ↦ a ⋆ 1_U` is a map of representations**: the test function of a product `b a` in the
group algebra is the image of `a ⋆ 1_U` under `b`, acting through the translation representation
`(g • f)(x) = f(g⁻¹ x)`. -/
theorem convIndicator_mul (b a : R[G]) :
    convIndicator R U hU (b * a) =
      (compactlySupportedRep R G G R).asAlgebraHom b (convIndicator R U hU a) := by
  induction b using MonoidAlgebra.induction_linear with
  | zero => simp
  | add b b' hb hb' => rw [add_mul, map_add, hb, hb', map_add, LinearMap.add_apply]
  | single g c =>
    rw [convIndicator_single_mul, Representation.asAlgebraHom_single, LinearMap.smul_apply]

/-- The indicator `1_U` of a compact open subgroup `U` is invariant under left translation by
`U`. -/
theorem le_stabilizer_convIndicator_one :
    (U : Subgroup G) ≤ (compactlySupportedRep R G G R).stabilizer (convIndicator R U hU 1) :=
  fun u hu ↦ Representation.mem_stabilizer.2 <| by
    rw [← one_smul R (compactlySupportedRep R G G R u _), ← convIndicator_single_mul, mul_one,
      ← one_mul (single u (1 : R)), convIndicator_mul_single_one_of_mem 1 hu]

variable (R U hU) in
/-- **The coset indicators**: the map of representations `R[G ⧸ U] → C_c^∞(G, R)` sending the
coset `g U` to its indicator `1_{gU}`. -/
def cosetIndicator :
    Representation.IntertwiningMap (Representation.ofMulAction R G (G ⧸ (U : Subgroup G)))
      (compactlySupportedRep R G G R) :=
  (compactlySupportedRep R G G R).cosetLift U (convIndicator R U hU 1)
    le_stabilizer_convIndicator_one

/-- The value of the image of `x ∈ R[G ⧸ U]` at `y` is the coefficient of `x` at `y U`. -/
@[simp]
theorem cosetIndicator_apply (x : R[G ⧸ (U : Subgroup G)]) (y : G) :
    (cosetIndicator R U hU x : LocallyConstant G R) y = x.coeff (y : G ⧸ (U : Subgroup G)) := by
  induction x using MonoidAlgebra.induction_linear with
  | zero => simp
  | add x x' hx hx' => simp [hx, hx']
  | single q c =>
    obtain ⟨g, rfl⟩ := QuotientGroup.mk_surjective q
    rw [cosetIndicator, Representation.cosetLift_single, ← convIndicator_single_mul, mul_one,
      convIndicator_apply]
    simp [Finsupp.mapDomain_single]

/-- **`R[G ⧸ U]` embeds into the test functions**, the coset `g U` going to its indicator. -/
theorem cosetIndicator_injective : Function.Injective (cosetIndicator R U hU) := by
  intro x x' h
  ext q
  obtain ⟨y, rfl⟩ := QuotientGroup.mk_surjective q
  rw [← cosetIndicator_apply (hU := hU), ← cosetIndicator_apply (hU := hU), h]

/-- The coset function `∑ c_b [bU]` of `a = ∑ c_b b` goes to the test function `a ⋆ 1_U`. -/
@[simp]
theorem cosetIndicator_mapDomain (a : R[G]) :
    cosetIndicator R U hU (mapDomain (QuotientGroup.mk : G → G ⧸ (U : Subgroup G)) a) =
      convIndicator R U hU a :=
  compactlySupported.ext fun x ↦ by
    rw [cosetIndicator_apply, convIndicator_apply, coeff_mapDomain]

/-- **The image of `R[G ⧸ U]` in the test functions** is the space of test functions fixed by right
translation by `U`. -/
theorem mem_range_cosetIndicator_iff {f : compactlySupported R G R} :
    f ∈ LinearMap.range (cosetIndicator R U hU).toLinearMap ↔
      ∀ u ∈ U, compactlySupportedRightRep R G R u f = f := by
  have h (u : G) : compactlySupportedRightRep R G R u f = f ↔
      ∀ x, (f : LocallyConstant G R) (x * u) = (f : LocallyConstant G R) x := by
    simp only [Subtype.ext_iff, LocallyConstant.ext_iff, compactlySupportedRightRep_apply_coe]
  simp only [h]
  refine ⟨?_, fun hf ↦ ?_⟩
  · rintro ⟨x, rfl⟩ u hu y
    rw [Representation.IntertwiningMap.toLinearMap_apply, cosetIndicator_apply,
      cosetIndicator_apply, QuotientGroup.mk_mul_of_mem y hu]
  · obtain ⟨a, rfl⟩ := (mem_range_convIndicator_iff (hU := hU)).2 hf
    exact ⟨_, cosetIndicator_mapDomain a⟩

end CommSemiring

section Exists

variable [IsTopologicalGroup G]

/-- **Every nonzero test function is some `a ⋆ 1_U`**, for a compact open subgroup `U` and an
element `a` of the group algebra. No assumption on the topological group `G` is needed. -/
theorem exists_convIndicator_eq_of_ne_zero [Semiring R] {f : compactlySupported R G R}
    (hf : f ≠ 0) :
    ∃ (U : OpenSubgroup G) (hU : IsCompact (U : Set G)) (a : R[G]), convIndicator R U hU a = f := by
  obtain ⟨y, hy⟩ : ∃ y, (f : LocallyConstant G R) y ≠ 0 := by
    by_contra! h
    exact hf (compactlySupported.ext h)
  have hfc := mem_compactlySupported.1 f.property
  let U : OpenSubgroup G := ⟨rightTranslationStabilizer (f : LocallyConstant G R),
    isOpen_rightTranslationStabilizer_of_hasCompactSupport
      (LocallyConstant.isLocallyConstant _) hfc⟩
  -- The stabilizer `U` is closed, and `y U` lies in the compact support of `f`.
  have hU : IsCompact (U : Set G) := by
    refine ((Homeomorph.mulLeft y).isCompact_preimage.2 hfc).of_isClosed_subset U.isClosed
      fun u hu ↦ subset_tsupport _ ?_
    rwa [mem_support, Homeomorph.coe_mulLeft, mem_rightTranslationStabilizer.1 hu]
  obtain ⟨a, ha⟩ := (mem_range_convIndicator_iff (hU := hU)).2 fun u hu ↦
    mem_rightTranslationStabilizer.1 hu
  exact ⟨U, hU, a, ha⟩

/-- **Every test function is some `a ⋆ 1_U`.** On a topological group with a compact open subgroup,
in particular on a locally profinite group, every locally constant function with compact support
is the test function `a ⋆ 1_U` of an element `a` of the group algebra, for some compact open
subgroup `U`. -/
theorem exists_convIndicator_eq [Semiring R] [Nonempty (CompactOpenSubgroup G)]
    (f : compactlySupported R G R) :
    ∃ (U : OpenSubgroup G) (hU : IsCompact (U : Set G)) (a : R[G]), convIndicator R U hU a = f := by
  by_cases hf : f = 0
  · let K := Classical.arbitrary (CompactOpenSubgroup G)
    exact ⟨K.toOpenSubgroup, K.isCompact, 0, by rw [map_zero, hf]⟩
  · exact exists_convIndicator_eq_of_ne_zero hf

/-- **A nonzero test function has a level**: it is a combination of indicators of cosets of a
compact open subgroup. No assumption on the topological group `G` is needed. -/
theorem exists_cosetIndicator_eq_of_ne_zero [CommSemiring R] {f : compactlySupported R G R}
    (hf : f ≠ 0) :
    ∃ (K : CompactOpenSubgroup G) (x : R[G ⧸ (K.toOpenSubgroup : Subgroup G)]),
      cosetIndicator R K.toOpenSubgroup K.isCompact x = f := by
  obtain ⟨U, hU, a, rfl⟩ := exists_convIndicator_eq_of_ne_zero hf
  exact ⟨⟨U, hU⟩, _, cosetIndicator_mapDomain a⟩

/-- Every test function is a combination of indicators of cosets of a compact open subgroup, as soon
as `G` has a compact open subgroup, for instance if `G` is locally profinite. -/
theorem exists_cosetIndicator_eq [CommSemiring R] [Nonempty (CompactOpenSubgroup G)]
    (f : compactlySupported R G R) :
    ∃ (K : CompactOpenSubgroup G) (x : R[G ⧸ (K.toOpenSubgroup : Subgroup G)]),
      cosetIndicator R K.toOpenSubgroup K.isCompact x = f := by
  obtain ⟨U, hU, a, rfl⟩ := exists_convIndicator_eq f
  exact ⟨⟨U, hU⟩, _, cosetIndicator_mapDomain a⟩

end Exists

/-- **Cutting a test function after removing a component.** If `q` sends each supported `b` into
the left coset `bK` and into an open subgroup `M`, then the test function at `K ⊓ M` of the
pushed-forward group-algebra element is the original test function restricted to `M`. No
injectivity of `q` is required. -/
theorem convIndicator_mapDomain_eq_indicator [Semiring R] [IsTopologicalGroup G]
    (K M : OpenSubgroup G) (hK : IsCompact (K : Set G)) (q : G → G) (a : R[G])
    (hq : ∀ b ∈ a.coeff.support, b⁻¹ * q b ∈ K) (hMq : ∀ b ∈ a.coeff.support, q b ∈ M) :
    ⇑(convIndicator R (K ⊓ M) (hK.inter_right M.isClosed) (mapDomain q a) :
        LocallyConstant G R) =
      (M : Set G).indicator (convIndicator R K hK a : LocallyConstant G R) := by
  classical
  funext x
  have hmem (b : G) (hb : b ∈ a.coeff.support) :
      (q b)⁻¹ * x ∈ (K ⊓ M).toSubgroup ↔ b⁻¹ * x ∈ K.toSubgroup ∧ x ∈ M := by
    have hcoset : (q b)⁻¹ * x ∈ K.toSubgroup ↔ b⁻¹ * x ∈ K.toSubgroup := by
      simpa only [mul_mul_inv_mul_cancel] using
        (K.toSubgroup.mul_mem_cancel_left (hq b hb) :
          (b⁻¹ * q b) * ((q b)⁻¹ * x) ∈ K.toSubgroup ↔ (q b)⁻¹ * x ∈ K.toSubgroup).symm
    simp only [OpenSubgroup.toSubgroup_inf, Subgroup.mem_inf,
      M.toSubgroup.mul_mem_cancel_left (M.toSubgroup.inv_mem (hMq b hb)), hcoset,
      OpenSubgroup.mem_toSubgroup]
  simp only [convIndicator_apply, coeff_mapDomain, ← Finsupp.mapDomain_comp,
    Finsupp.mapDomain_apply, Finsupp.sum, Function.comp_apply, Set.indicator_apply,
    SetLike.mem_coe]
  split_ifs with hx
  · apply Finset.sum_congr rfl
    intro b hb
    simp only [Finsupp.single_apply, eq_comm (a := (x : G ⧸ (K ⊓ M).toSubgroup)),
      eq_comm (a := (x : G ⧸ K.toSubgroup)), QuotientGroup.eq, hmem b hb, hx, and_true]
  · apply Finset.sum_eq_zero
    intro b hb
    simp only [Finsupp.single_apply, eq_comm (a := (x : G ⧸ (K ⊓ M).toSubgroup)),
      QuotientGroup.eq, hmem b hb, hx, and_false, ite_false]

end TauCeti
