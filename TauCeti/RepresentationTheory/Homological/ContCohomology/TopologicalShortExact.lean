/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.GroupAction.QuotientAddGroup
public import TauCeti.RepresentationTheory.Homological.ContCohomology.ExplicitFunctoriality

/-!
# The connecting map `H¹(G, C) → H²(G, A)` for topological coefficients

Let `G` be a topological group and `0 → A → B → C → 0` an exact sequence of topological
`G`-modules in which `A → B` is a topological embedding and `B → C` has a continuous set-theoretic
section. Then every continuous cochain with values in `C` lifts to `B`, and every continuous cochain
with values in `B` that vanishes in `C` comes from `A`. So there is a connecting map

`δ : H¹(G, C) → H²(G, A)`

on the explicit low-degree cohomology of continuous inhomogeneous cocycles, and the sequence
`H¹(G, B) → H¹(G, C) → H²(G, A) → H²(G, B) → H²(G, C)` is exact.

The example this is for is the reduction sequence `0 → M → M → M/n → 0` of a compact Hausdorff
module `M` on which multiplication by `n` is injective and whose quotient `M/n` is discrete, such as
a Tate twist `ℤ_ℓ(j)` with `n = ℓʳ` (`TauCeti.ContCohomology.TopologicalShortExact.ofNSMul`). There
the exact sequence computes the classes in `H²(G, M)` that are killed by `n` and those that are
divisible by `n`.

Every short exact sequence of discrete modules is an example; `ShortExact.lean` specializes the
connecting map to that case. In terms of Mathlib's homogeneous cochains, the connecting maps for
topological coefficients are `CategoryTheory.ShortComplex.TopShortExact.delta`. Those start from a
short complex of bundled representations of a group in one universe. The explicit groups `H¹` and
`H²` are formed from unbundled modules over a monoid, and so are the sequences here.

## Main definitions

* `TauCeti.ContCohomology.TopologicalShortExact`: the exact sequences above.
* `TauCeti.ContCohomology.TopologicalShortExact.ofNSMul`: the sequence `0 → M → M → N → 0` with
  first map multiplication by `n`, for `M` compact and `N` discrete.
* `TauCeti.ContCohomology.TopologicalShortExact.ofDiscreteQuotient`: the sequence
  `0 → ker q → B → C → 0` of a continuous surjection `q` onto a discrete module `C`.
* `TauCeti.ContCohomology.TopologicalShortExact.explicitDelta1`: the connecting map.

## Main results

* `TauCeti.ContCohomology.TopologicalShortExact.explicitDelta1_apply` and
  `TauCeti.ContCohomology.TopologicalShortExact.exists_explicitDelta1_eq`: `δ` on representatives.
* `TauCeti.ContCohomology.TopologicalShortExact.range_explicitCoeff1_proj`,
  `TauCeti.ContCohomology.TopologicalShortExact.range_explicitDelta1` and
  `TauCeti.ContCohomology.TopologicalShortExact.range_explicitCoeff2_incl`: exactness at
  `H¹(G, C)`, at `H²(G, A)` and at `H²(G, B)`.
* `TauCeti.ContCohomology.TopologicalShortExact.nsmul_eq_zero_iff_mem_range_explicitDelta1` and
  `TauCeti.ContCohomology.TopologicalShortExact.exists_nsmul_eq_iff_explicitCoeff2_proj_eq_zero`:
  the `n`-torsion and the multiples of `n` in `H²(G, M)`, for the sequence of multiplication by
  `n`.

## References

* J. Neukirch, A. Schmidt, K. Wingberg, *Cohomology of Number Fields*, 2nd ed., Springer (2008),
  Chapter II, §7, Lemma 2.7.2.
* J. Tate, *Relations between `K₂` and Galois cohomology*, Invent. Math. 36 (1976), 257–274, §2.
-/

public section

noncomputable section

namespace TauCeti.ContCohomology

open Topology

/-- A short exact sequence `0 → A → B → C → 0` of topological `G`-modules in which `A → B` is a
topological embedding and `B → C` has a continuous set-theoretic section. These are the conditions
under which continuous cochains with values in `A`, `B` and `C` form exact sequences. -/
@[ext]
structure TopologicalShortExact (G : Type*) [Monoid G]
    (A : Type*) [AddCommGroup A] [TopologicalSpace A] [DistribMulAction G A]
    (B : Type*) [AddCommGroup B] [TopologicalSpace B] [DistribMulAction G B]
    (C : Type*) [AddCommGroup C] [TopologicalSpace C] [DistribMulAction G C] where
  /-- The inclusion `A → B`. -/
  incl : A →+[G] B
  /-- The projection `B → C`. -/
  proj : B →+[G] C
  /-- The inclusion is a topological embedding. -/
  isEmbedding_incl : IsEmbedding incl
  /-- The projection is continuous. -/
  continuous_proj : Continuous proj
  /-- The sequence is exact in the middle. -/
  exact : Function.Exact incl proj
  /-- The projection has a continuous set-theoretic section. -/
  exists_continuous_section : ∃ s : C → B, Continuous s ∧ Function.RightInverse s proj

namespace TopologicalShortExact

section Cochains

variable {G : Type*} [Monoid G]
  {A : Type*} [AddCommGroup A] [TopologicalSpace A] [DistribMulAction G A]
  {B : Type*} [AddCommGroup B] [TopologicalSpace B] [DistribMulAction G B]
  {C : Type*} [AddCommGroup C] [TopologicalSpace C] [DistribMulAction G C]
  (S : TopologicalShortExact G A B C) {X : Type*} [TopologicalSpace X]

/-- The composite `A → B → C` is zero. -/
@[simp]
theorem proj_incl (a : A) : S.proj (S.incl a) = 0 :=
  S.exact.apply_apply_eq_zero a

/-- The projection `B → C` is surjective. -/
theorem proj_surjective : Function.Surjective S.proj :=
  let ⟨_, _, hs⟩ := S.exists_continuous_section
  hs.surjective

/-- A continuous map to `C` lifts to a continuous map to `B`. -/
theorem exists_continuous_proj_comp_eq {f : X → C} (hf : Continuous f) :
    ∃ e : X → B, Continuous e ∧ ∀ x, S.proj (e x) = f x :=
  let ⟨s, hs, hps⟩ := S.exists_continuous_section
  ⟨s ∘ f, hs.comp hf, fun x ↦ hps (f x)⟩

/-- A continuous map to `B` which vanishes in `C` comes from a continuous map to `A`. -/
theorem exists_continuous_incl_comp_eq {e : X → B} (he : Continuous e)
    (h : ∀ x, S.proj (e x) = 0) : ∃ a : X → A, Continuous a ∧ ∀ x, S.incl (a x) = e x := by
  choose a ha using fun x ↦ (S.exact (e x)).1 (h x)
  exact ⟨a, S.isEmbedding_incl.continuous_iff.2 (by simpa [Function.comp_def, ha] using he), ha⟩

end Cochains

/-- **The reduction sequence of a compact module**: `0 → M → M → N → 0`, with first map
multiplication by `n`, for a compact Hausdorff `G`-module `M` on which multiplication by `n` is
injective, and a surjection `q` with kernel `n M` onto a discrete `G`-module `N`. -/
def ofNSMul {G : Type*} [Monoid G]
    {M : Type*} [AddCommGroup M] [TopologicalSpace M] [IsTopologicalAddGroup M] [CompactSpace M]
    [T2Space M] [DistribMulAction G M]
    {N : Type*} [AddCommGroup N] [TopologicalSpace N] [DiscreteTopology N] [DistribMulAction G N]
    (n : ℕ) (hn : Function.Injective fun m : M ↦ n • m) (q : M →+[G] N) (hq : Continuous q)
    (hqs : Function.Surjective q) (hker : ∀ m, q m = 0 ↔ ∃ m', n • m' = m) :
    TopologicalShortExact G M M N where
  incl := { nsmulAddMonoidHom n with map_smul' := fun g m ↦ (smul_comm g n m).symm }
  proj := q
  -- the underlying function of `incl` is `m ↦ n • m`, by definition
  isEmbedding_incl := ((continuous_nsmul n).isClosedEmbedding hn).isEmbedding
  continuous_proj := hq
  exact m := (hker m).trans (by simp [← DistribMulActionHom.toFun_eq_coe])
  exists_continuous_section :=
    ⟨Function.surjInv hqs, continuous_of_discreteTopology, Function.surjInv_eq hqs⟩

section OfNSMul

variable {G : Type*} [Monoid G]
  {M : Type*} [AddCommGroup M] [TopologicalSpace M] [IsTopologicalAddGroup M] [CompactSpace M]
  [T2Space M] [DistribMulAction G M]
  {N : Type*} [AddCommGroup N] [TopologicalSpace N] [DiscreteTopology N] [DistribMulAction G N]
  {n : ℕ} (hn : Function.Injective fun m : M ↦ n • m) (q : M →+[G] N) (hq : Continuous q)
  (hqs : Function.Surjective q) (hker : ∀ m, q m = 0 ↔ ∃ m', n • m' = m)

@[simp]
theorem ofNSMul_incl_apply (m : M) : (ofNSMul n hn q hq hqs hker).incl m = n • m := (rfl)

@[simp]
theorem ofNSMul_proj : (ofNSMul n hn q hq hqs hker).proj = q := (rfl)

end OfNSMul

/-- **The sequence of a discrete quotient**: `0 → ker q → B → C → 0`, for a continuous equivariant
surjection `q` of a topological `G`-module `B` onto a discrete `G`-module `C`. -/
def ofDiscreteQuotient {G : Type*} [Monoid G]
    {B : Type*} [AddCommGroup B] [TopologicalSpace B] [DistribMulAction G B]
    {C : Type*} [AddCommGroup C] [TopologicalSpace C] [DiscreteTopology C] [DistribMulAction G C]
    (q : B →+[G] C) (hq : Continuous q) (hqs : Function.Surjective q) :
    TopologicalShortExact G (q : B →+ C).ker B C where
  incl := q.kerSubtype
  proj := q
  isEmbedding_incl := by simpa [funext q.kerSubtype_apply] using IsEmbedding.subtypeVal
  continuous_proj := hq
  exact := by
    rw [funext q.kerSubtype_apply]
    exact (q : B →+ C).toIntLinearMap.exact_subtype_ker_map
  exists_continuous_section :=
    ⟨Function.surjInv hqs, continuous_of_discreteTopology, Function.surjInv_eq hqs⟩

section OfDiscreteQuotient

variable {G : Type*} [Monoid G]
  {B : Type*} [AddCommGroup B] [TopologicalSpace B] [DistribMulAction G B]
  {C : Type*} [AddCommGroup C] [TopologicalSpace C] [DiscreteTopology C] [DistribMulAction G C]
  (q : B →+[G] C) (hq : Continuous q) (hqs : Function.Surjective q)

@[simp]
theorem ofDiscreteQuotient_incl : (ofDiscreteQuotient q hq hqs).incl = q.kerSubtype := (rfl)

@[simp]
theorem ofDiscreteQuotient_proj : (ofDiscreteQuotient q hq hqs).proj = q := (rfl)

end OfDiscreteQuotient

section Delta

variable {G : Type*} [Monoid G] [TopologicalSpace G]
  {A : Type*} [AddCommGroup A] [TopologicalSpace A] [DistribMulAction G A]
  {B : Type*} [AddCommGroup B] [TopologicalSpace B] [IsTopologicalAddGroup B]
  [DistribMulAction G B] [ContinuousSMul G B]
  {C : Type*} [AddCommGroup C] [TopologicalSpace C] [DistribMulAction G C]
  (S : TopologicalShortExact G A B C)

omit [TopologicalSpace G] [IsTopologicalAddGroup B] [ContinuousSMul G B] in
/-- The projection to `C` commutes with the differential. -/
private theorem proj_d1 (e : G → B) (p : G × G) :
    S.proj (d1 G B e p) = d1 G C (fun g ↦ S.proj (e g)) p :=
  map_d1_apply (S.proj : B →+ C) (map_smul S.proj) e p.1 p.2

omit [TopologicalSpace G] [IsTopologicalAddGroup B] [ContinuousSMul G B] in
/-- If `e` lies over a `1`-cocycle `f` on `C`, then its coboundary `d¹ e` vanishes in `C`. -/
theorem proj_d1_eq_zero {e : G → B} {f : G → C} (hef : ∀ g, S.proj (e g) = f g)
    (hf : groupCohomology.IsCocycle₁ f) (p : G × G) : S.proj (d1 G B e p) = 0 := by
  rw [S.proj_d1, funext hef, d1_apply_eq_zero_iff.2 hf, Pi.zero_apply]

omit [TopologicalSpace G] [IsTopologicalAddGroup B] [ContinuousSMul G B] in
/-- The inclusion of `A` commutes with the differential. -/
private theorem incl_d1 (u : G → A) (p : G × G) :
    S.incl (d1 G A u p) = d1 G B (fun g ↦ S.incl (u g)) p :=
  map_d1_apply (S.incl : A →+ B) (map_smul S.incl) u p.1 p.2

omit [ContinuousSMul G B] in
/-- The coefficient map of the projection to `C` on `2`-cocycles. -/
private theorem cocyclesMap2_proj_apply [IsTopologicalAddGroup C] (b : Z2 G B) (p : G × G) :
    (cocyclesMap2 G B G C (.id G) (S.proj : B →+ C) S.continuous_proj (map_smul S.proj) b :
      G × G → C) p = S.proj ((b : G × G → B) p) :=
  cocyclesMap2_apply G B G C (.id G) (S.proj : B →+ C) S.continuous_proj _ b p.1 p.2

omit [ContinuousSMul G B] in
/-- The coefficient map of the inclusion of `A` on `2`-cocycles. -/
private theorem cocyclesMap2_incl_apply [IsTopologicalAddGroup A] (a : Z2 G A) (p : G × G) :
    (cocyclesMap2 G A G B (.id G) (S.incl : A →+ B) S.isEmbedding_incl.continuous
      (map_smul S.incl) a : G × G → B) p = S.incl ((a : G × G → A) p) :=
  cocyclesMap2_apply G A G B (.id G) (S.incl : A →+ B) S.isEmbedding_incl.continuous _ a p.1 p.2

/-- The independence of all choices: if `a` becomes the coboundary of `e` in `B`, and the image of
`e` in `C` is a coboundary, then `a` is a coboundary. -/
private theorem mem_B2_of_proj_comp_mem_B1 [IsTopologicalAddGroup A] {e : G → B}
    (he : Continuous e) (hproj : (fun g ↦ S.proj (e g)) ∈ B1 G C) {a : G × G → A}
    (hae : ∀ p, S.incl (a p) = d1 G B e p) : a ∈ B2 G A := by
  obtain ⟨c, hc⟩ := mem_B1_iff.1 hproj
  obtain ⟨b, rfl⟩ := S.proj_surjective c
  obtain ⟨u, hu, hub⟩ := S.exists_continuous_incl_comp_eq (e := e - d0 G B b)
    (he.sub (continuous_d0_apply b)) fun g ↦ by simp [← hc g]
  refine mem_B2_iff.2 ⟨u, hu, funext fun p ↦ S.isEmbedding_incl.injective ?_⟩
  have h : d1 G B (e - d0 G B b) = d1 G B e := by rw [map_sub, d1_comp_d0_apply, sub_zero]
  rw [hae, ← h, ← funext hub]
  exact S.incl_d1 u p

variable [IsTopologicalAddGroup A] [IsTopologicalAddGroup C] [ContinuousMul G]
  [ContinuousSMul G A] [ContinuousSMul G C]

/-- The graph of the connecting map: `x` is the class of a cocycle on `C` with a continuous lift `e`
to `B`, and `y` is the class of a cocycle on `A` whose image in `B` is the coboundary of `e`. -/
private def IsDelta1 (x : H1 G C) (y : H2 G A) : Prop :=
  ∃ (f : Z1 G C) (e : G → B) (a : Z2 G A), (f : H1 G C) = x ∧ (a : H2 G A) = y ∧ Continuous e ∧
    (∀ g, S.proj (e g) = (f : G → C) g) ∧ ∀ p, S.incl ((a : G × G → A) p) = d1 G B e p

omit [ContinuousSMul G B] in
variable {S} in
private theorem IsDelta1.sub {x x' : H1 G C} {y y' : H2 G A} (h : S.IsDelta1 x y)
    (h' : S.IsDelta1 x' y') : S.IsDelta1 (x - x') (y - y') := by
  obtain ⟨f, e, a, rfl, rfl, he, hef, hae⟩ := h
  obtain ⟨f', e', a', rfl, rfl, he', hef', hae'⟩ := h'
  exact ⟨f - f', e - e', a - a', QuotientAddGroup.mk_sub _ _ _, QuotientAddGroup.mk_sub _ _ _,
    he.sub he', fun g ↦ by simp [hef, hef'], fun p ↦ by simp [hae, hae', map_sub]⟩

variable {S} in
private theorem IsDelta1.eq_zero {y : H2 G A} (h : S.IsDelta1 0 y) : y = 0 := by
  obtain ⟨f, e, a, hf, rfl, he, hef, hae⟩ := h
  refine H2pi_eq_zero_iff.2 (S.mem_B2_of_proj_comp_mem_B1 he ?_ hae)
  rw [funext hef]
  exact H1pi_eq_zero_iff.1 hf

omit [IsTopologicalAddGroup C] [ContinuousSMul G A] [ContinuousSMul G C] in
/-- The coboundary of a continuous lift of a `1`-cocycle on `C` comes from a `2`-cocycle on `A`. -/
private theorem exists_incl_eq_d1 {f : G → C} (hf : groupCohomology.IsCocycle₁ f) {e : G → B}
    (he : Continuous e) (hef : ∀ g, S.proj (e g) = f g) :
    ∃ a : Z2 G A, ∀ p, S.incl ((a : G × G → A) p) = d1 G B e p :=
  let ⟨a, ha, hae⟩ := S.exists_continuous_incl_comp_eq (continuous_d1_apply he)
    (S.proj_d1_eq_zero hef hf)
  ⟨⟨a, mem_Z2_of_continuous_of_injective_comp_mem_Z2 (φ := S.incl) S.isEmbedding_incl.injective
    (map_smul S.incl) ha hae (B2_le_Z2 G B (mem_B2_iff.2 ⟨e, he, rfl⟩))⟩, hae⟩

private theorem exists_isDelta1 (x : H1 G C) : ∃ y, S.IsDelta1 x y := by
  obtain ⟨f, rfl⟩ := QuotientAddGroup.mk_surjective x
  obtain ⟨hfc, hf⟩ := mem_Z1_iff.1 f.property
  obtain ⟨e, he, hef⟩ := S.exists_continuous_proj_comp_eq hfc
  obtain ⟨a, hae⟩ := S.exists_incl_eq_d1 hf he hef
  exact ⟨_, f, e, a, rfl, rfl, he, hef, hae⟩

/-- **The connecting map** `δ : H¹(G, C) → H²(G, A)`. Lift a continuous `1`-cocycle on `C` to a
continuous `1`-cochain on `B`; its coboundary comes from a `2`-cocycle on `A`, whose class is the
value of `δ`. See `TauCeti.ContCohomology.TopologicalShortExact.explicitDelta1_apply`. -/
def explicitDelta1 : H1 G C →+ H2 G A :=
  AddMonoidHom.mk' (fun x ↦ (S.exists_isDelta1 x).choose) fun x x' ↦ by
    have h := (((S.exists_isDelta1 (x + x')).choose_spec.sub (S.exists_isDelta1 x).choose_spec).sub
      (S.exists_isDelta1 x').choose_spec)
    rw [add_sub_cancel_left, sub_self] at h
    exact sub_eq_zero.1 ((sub_sub _ _ _).symm.trans h.eq_zero)

private theorem isDelta1_explicitDelta1 (x : H1 G C) : S.IsDelta1 x (S.explicitDelta1 x) :=
  (S.exists_isDelta1 x).choose_spec

variable {S} in
private theorem IsDelta1.explicitDelta1_eq {x : H1 G C} {y : H2 G A} (h : S.IsDelta1 x y) :
    S.explicitDelta1 x = y :=
  sub_eq_zero.1 (((sub_self x) ▸ (S.isDelta1_explicitDelta1 x).sub h :).eq_zero)

/-- **The connecting map on representatives.** For any continuous lift `e` to `B` of a continuous
`1`-cocycle `f` on `C`, and any `2`-cocycle `a` on `A` whose image in `B` is the coboundary of `e`,
`δ [f] = [a]`. Such an `a` always exists, by
`TauCeti.ContCohomology.TopologicalShortExact.exists_explicitDelta1_eq`. -/
theorem explicitDelta1_apply (f : Z1 G C) {e : G → B} (he : Continuous e)
    (hef : ∀ g, S.proj (e g) = (f : G → C) g) (a : Z2 G A)
    (hae : ∀ p, S.incl ((a : G × G → A) p) = d1 G B e p) :
    S.explicitDelta1 (f : H1 G C) = (a : H2 G A) :=
  IsDelta1.explicitDelta1_eq ⟨f, e, a, rfl, rfl, he, hef, hae⟩

/-- **The connecting map from any lift.** For any continuous lift `e` to `B` of a continuous
`1`-cocycle `f` on `C`, the coboundary of `e` is the image of a `2`-cocycle on `A`, and `δ [f]` is
the class of that cocycle. -/
theorem exists_explicitDelta1_eq (f : Z1 G C) {e : G → B} (he : Continuous e)
    (hef : ∀ g, S.proj (e g) = (f : G → C) g) :
    ∃ a : Z2 G A, (∀ p, S.incl ((a : G × G → A) p) = d1 G B e p) ∧
      S.explicitDelta1 (f : H1 G C) = (a : H2 G A) :=
  (S.exists_incl_eq_d1 (mem_Z1_iff.1 f.property).2 he hef).imp fun a hae ↦
    ⟨hae, S.explicitDelta1_apply f he hef a hae⟩

/-- **Exactness at `H¹(G, C)`**: the connecting map vanishes exactly on the classes that come from
`H¹(G, B)`. -/
theorem range_explicitCoeff1_proj :
    (explicitCoeff1 G B S.proj S.continuous_proj).range = S.explicitDelta1.ker := by
  ext x
  rw [AddMonoidHom.mem_ker]
  constructor
  · rintro ⟨x, rfl⟩
    obtain ⟨c, rfl⟩ := QuotientAddGroup.mk_surjective x
    obtain ⟨hc, hcoc⟩ := mem_Z1_iff.1 c.property
    rw [explicitCoeff1_mk]
    refine (S.explicitDelta1_apply _ hc (fun g ↦
      (cocyclesMap1_apply G B G C (.id G) (S.proj : B →+ C) S.continuous_proj _ c g).symm) 0
      fun p ↦ ?_).trans (QuotientAddGroup.mk_zero _)
    simp [d1_apply_eq_zero_iff.2 hcoc]
  · intro hx
    obtain ⟨f, e, a, rfl, ha, he, hef, hae⟩ := S.isDelta1_explicitDelta1 x
    obtain ⟨u, hu, hua⟩ := mem_B2_iff.1 (H2pi_eq_zero_iff.1 (ha.trans hx))
    have hc : e - (fun g ↦ S.incl (u g)) ∈ Z1 G B := by
      refine mem_Z1_iff.2 ⟨he.sub (S.isEmbedding_incl.continuous.comp hu), ?_⟩
      rw [← d1_apply_eq_zero_iff, map_sub, sub_eq_zero]
      exact funext fun p ↦ by rw [← hae, ← hua, S.incl_d1]
    refine ⟨((⟨_, hc⟩ : Z1 G B) : H1 G B), ?_⟩
    rw [explicitCoeff1_mk]
    refine congrArg _ (Subtype.ext (funext fun g ↦ (cocyclesMap1_apply ..).trans ?_))
    simp [hef]

/-- **Exactness at `H²(G, A)`**: the values of the connecting map are the classes that vanish in
`H²(G, B)`. -/
theorem range_explicitDelta1 :
    S.explicitDelta1.range = (explicitCoeff2 G A S.incl S.isEmbedding_incl.continuous).ker := by
  ext y
  rw [AddMonoidHom.mem_ker]
  constructor
  · rintro ⟨x, rfl⟩
    obtain ⟨f, e, a, rfl, ha, he, -, hae⟩ := S.isDelta1_explicitDelta1 x
    rw [← ha, explicitCoeff2_mk, H2pi_eq_zero_iff, mem_B2_iff]
    exact ⟨e, he, funext fun p ↦ (hae p).symm.trans (S.cocyclesMap2_incl_apply a p).symm⟩
  · intro hy
    obtain ⟨a, rfl⟩ := QuotientAddGroup.mk_surjective y
    rw [explicitCoeff2_mk, H2pi_eq_zero_iff, mem_B2_iff] at hy
    obtain ⟨e, he, hea⟩ := hy
    have hae (p : G × G) : S.incl ((a : G × G → A) p) = d1 G B e p :=
      (S.cocyclesMap2_incl_apply a p).symm.trans (congrFun hea p).symm
    have hf : (fun g ↦ S.proj (e g)) ∈ Z1 G C := by
      refine mem_Z1_iff.2 ⟨S.continuous_proj.comp he, d1_apply_eq_zero_iff.1 (funext fun p ↦ ?_)⟩
      rw [← S.proj_d1, ← hae, S.proj_incl, Pi.zero_apply]
    exact ⟨_, S.explicitDelta1_apply ⟨_, hf⟩ he (fun _ ↦ rfl) a hae⟩

/-- **Exactness at `H²(G, B)`**: a class in `H²(G, B)` comes from `H²(G, A)` exactly when it
vanishes in `H²(G, C)`. -/
theorem range_explicitCoeff2_incl :
    (explicitCoeff2 G A S.incl S.isEmbedding_incl.continuous).range =
      (explicitCoeff2 G B S.proj S.continuous_proj).ker := by
  ext y
  rw [AddMonoidHom.mem_ker]
  constructor
  · rintro ⟨x, rfl⟩
    obtain ⟨a, rfl⟩ := QuotientAddGroup.mk_surjective x
    rw [explicitCoeff2_mk, explicitCoeff2_mk, H2pi_eq_zero_iff]
    convert (B2 G C).zero_mem
    exact funext fun p ↦ by
      rw [S.cocyclesMap2_proj_apply, S.cocyclesMap2_incl_apply, S.proj_incl, Pi.zero_apply]
  · intro hy
    obtain ⟨b, rfl⟩ := QuotientAddGroup.mk_surjective y
    rw [explicitCoeff2_mk, H2pi_eq_zero_iff, mem_B2_iff] at hy
    obtain ⟨u, hu, hub⟩ := hy
    obtain ⟨e, he, heu⟩ := S.exists_continuous_proj_comp_eq hu
    have hbe : (b : G × G → B) - d1 G B e ∈ Z2 G B :=
      sub_mem b.property (B2_le_Z2 G B (mem_B2_iff.2 ⟨e, he, rfl⟩))
    obtain ⟨a, ha, hae⟩ := S.exists_continuous_incl_comp_eq (mem_Z2_iff.1 hbe).1 fun p ↦ by
      rw [Pi.sub_apply, map_sub, S.proj_d1, funext heu, hub, S.cocyclesMap2_proj_apply, sub_self]
    have haZ : a ∈ Z2 G A := mem_Z2_of_continuous_of_injective_comp_mem_Z2
      (φ := S.incl) S.isEmbedding_incl.injective (map_smul S.incl) ha hae hbe
    refine ⟨((⟨a, haZ⟩ : Z2 G A) : H2 G A), ?_⟩
    rw [explicitCoeff2_mk, H2pi_eq_iff, mem_B2_iff]
    refine ⟨-e, he.neg, funext fun p ↦ ?_⟩
    rw [Pi.sub_apply, S.cocyclesMap2_incl_apply, hae, map_neg, Pi.neg_apply, Pi.sub_apply,
      sub_sub_cancel_left]

end Delta

section NSMul

variable {G : Type*} [Monoid G] [TopologicalSpace G] [ContinuousMul G]
  {M : Type*} [AddCommGroup M] [TopologicalSpace M] [IsTopologicalAddGroup M]
  [DistribMulAction G M] [ContinuousSMul G M]
  {N : Type*} [AddCommGroup N] [TopologicalSpace N] [IsTopologicalAddGroup N]
  [DistribMulAction G N] [ContinuousSMul G N]
  (S : TopologicalShortExact G M M N) {n : ℕ} (hS : ∀ m, S.incl m = n • m) {y : H2 G M}

include hS

/-- **The `n`-torsion of `H²(G, M)`**: if the first map of `0 → M → M → N → 0` is multiplication by
`n`, then a class in `H²(G, M)` is killed by `n` exactly when it is a value of the connecting map
`H¹(G, N) → H²(G, M)`. -/
theorem nsmul_eq_zero_iff_mem_range_explicitDelta1 : n • y = 0 ↔ y ∈ S.explicitDelta1.range := by
  rw [range_explicitDelta1, AddMonoidHom.mem_ker, explicitCoeff2_eq_nsmul G M _ _ hS]

/-- **Divisibility by `n` in `H²(G, M)`**: if the first map of `0 → M → M → N → 0` is multiplication
by `n`, then a class in `H²(G, M)` is divisible by `n` exactly when it vanishes in `H²(G, N)`. -/
theorem exists_nsmul_eq_iff_explicitCoeff2_proj_eq_zero :
    (∃ x, n • x = y) ↔ explicitCoeff2 G M S.proj S.continuous_proj y = 0 := by
  rw [← AddMonoidHom.mem_ker, ← range_explicitCoeff2_incl]
  exact exists_congr fun x ↦ by rw [explicitCoeff2_eq_nsmul G M _ _ hS]

end NSMul

end TopologicalShortExact

end TauCeti.ContCohomology

end
