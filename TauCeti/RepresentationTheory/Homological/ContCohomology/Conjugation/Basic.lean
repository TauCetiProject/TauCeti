/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RepresentationTheory.Homological.ContCohomology.ExplicitFunctoriality.Subgroup
public import TauCeti.Topology.Algebra.Group.Basic

/-!
# Conjugation on explicit continuous cohomology in degrees one and two

If `N` is a normal subgroup of a group `G` with separately continuous multiplication, conjugation by
`g` on `N`, together with the action of `g` on coefficients, is a compatible pair. This file
packages the resulting map on the explicit quotient `H¹(N, M)`. The theorem
`explicitMap1_eq_of_conj` identifies the maps on `H¹` of compatible pairs differing by conjugation
and the corresponding coefficient action, up to a coefficient map in
`explicitMap1_eq_explicitCoeff1_of_conj`, and `explicitMap2_eq_of_conj` does so on `H²`. The
subgroup map uses inverse conjugation `h ↦ g⁻¹ h g`, so that its coefficient component is the left
action `m ↦ g • m`.

The construction is functorial in `g`, hence gives the expected `G`-action.  When `g` belongs to
`N`, the induced map is the identity: the conjugate of a cocycle minus the original is the
principal cocycle attached to `c g`. So the action descends to `G ⧸ N` (`quotientMk_smul_H1`).
The file records the algebraic degree-one and degree-two components of the corresponding bar
homotopy and specializes their identities to continuous cocycles, including the degree-two cocycle
identity that expresses the conjugation difference as a coboundary.

A continuous `N`-equivariant coefficient map `f` with `f (g • m) = k • g • f m` intertwines the
two conjugation actions of `g` up to the same factor `k` (`explicitCoeff1_smul_of_map_smul`). This
is how a cyclotomic twist of the coefficients appears in the Galois action on `H¹`. For a subgroup
`U` that contains `N`, the identification of `H¹(N.subgroupOf U, M)` with `H¹(N, M)` respects
conjugation by `U` (`h1SubgroupOfEquiv_smul`).
-/

public section

namespace TauCeti.ContCohomology

open _root_.Subgroup

universe uG uH uM uN uK uA

section Conjugation

variable (G : Type uG) [Group G] [TopologicalSpace G]
  (M : Type uM) [AddCommGroup M] [TopologicalSpace M] [IsTopologicalAddGroup M]
  [DistribMulAction G M] [ContinuousSMul G M]
  (H : Type uH) [Monoid H] [TopologicalSpace H]
  (N : Type uN) [AddCommGroup N] [TopologicalSpace N] [IsTopologicalAddGroup N]
  [actN : DistribMulAction H N] [ContinuousSMul H N]

/-- Conjugating the group map of a compatible pair and composing its coefficient map with the
same group element's action leaves the map on explicit `H¹` unchanged. This is the
compatible-pair form of the conjugation invariance in Neukirch, Schmidt and Wingberg,
*Cohomology of Number Fields*, Chapter I, §5. -/
theorem explicitMap1_eq_of_conj
    (φ ψ : H →ₜ* G) (f q : M →+ N) (hf : Continuous f)
    (hφ : ∀ (h : H) (m : M), f (φ h • m) = h • f m)
    (g : G) (hconj : ∀ h, ψ h = g⁻¹ * φ h * g)
    (hqf : ∀ m, q m = f (g • m)) :
    explicitMap1 G M H N ψ q
      ((hf.comp (continuous_const.smul continuous_id)).congr fun m => (hqf m).symm)
      (fun h m => by
        calc
          q (ψ h • m) = f (g • (ψ h • m)) := hqf _
          _ = f (φ h • (g • m)) := by
            rw [hconj, mul_smul, mul_smul, smul_inv_smul]
          _ = h • f (g • m) := hφ _ _
          _ = h • q m := congrArg (h • ·) (hqf m).symm) =
      explicitMap1 G M H N φ f hf hφ := by
  apply AddMonoidHom.ext
  intro x
  induction x using QuotientAddGroup.induction_on with
  | _ c =>
    rw [explicitMap1_mk, explicitMap1_mk, H1pi_eq_iff]
    refine mem_B1_iff.2 ⟨f ((c : G → M) g), fun h => ?_⟩
    simp only [Pi.sub_apply, cocyclesMap1_apply, hqf, hconj]
    rw [groupCohomology.smul_apply_inv_mul_mul_of_isCocycle₁ (mem_Z1_iff.1 c.property).2,
      map_add, map_sub, hφ]
    abel

variable {G M H N} in
/-- The form of `explicitMap1_eq_of_conj` with a coefficient map: if `ψ` is the conjugate of `φ` by
`g`, and `q` is `m ↦ B (f (g • m))` for an equivariant map `B : N → N'`, then the map on `H¹` of
`(ψ, q)` is that of `(φ, f)` followed by the coefficient map of `B`. -/
theorem explicitMap1_eq_explicitCoeff1_of_conj {N' : Type*} [AddCommGroup N'] [TopologicalSpace N']
    [IsTopologicalAddGroup N'] [actN' : DistribMulAction H N'] [ContinuousSMul H N']
    {φ ψ : H →ₜ* G} {f : M →+ N} {q : M →+ N'} {hf : Continuous f} {hq : Continuous q}
    {hφ : ∀ (h : H) (m : M), f (φ h • m) = h • f m}
    {hψ : ∀ (h : H) (m : M), q (ψ h • m) = h • q m}
    (g : G) (hconj : ∀ h, ψ h = g⁻¹ * φ h * g) (B : N →+[H] N') (hB : Continuous B)
    (hqf : ∀ m, q m = B (f (g • m))) (x : H1 G M) :
    explicitMap1 G M H N' ψ q hq hψ x =
      explicitCoeff1 H N B hB (explicitMap1 G M H N φ f hf hφ x) := by
  have h := explicitMap1_eq_of_conj G M H N' φ ψ ((B : N →+ N').comp f) q (hB.comp hf)
    (fun h m ↦ by simp [hφ]) g hconj hqf
  rw [h, explicitCoeff1_eq_explicitMap1, ← AddMonoidHom.comp_apply,
    ← explicitMap1_comp G M H N φ f hf hφ H N' (.id H) (B : N →+ N') hB fun h n ↦ B.map_smul h n]
  exact DFunLike.congr_fun (explicitMap1_congr_of_eq G M H N' _ _ _ _ (by ext; simp) rfl) x

end Conjugation

section

variable {G : Type uG} [Group G] [TopologicalSpace G] [SeparatelyContinuousMul G]
  {M : Type uM} [AddCommGroup M] [TopologicalSpace M] [IsTopologicalAddGroup M]
  [DistribMulAction G M] [ContinuousSMul G M]

/-- The degree-one component of the bar homotopy for inverse conjugation. -/
def inverseConjugationHomotopy1 {K : Type uK} {A : Type uA} (g : K) (c : K → A) : A :=
  c g

/-- The defining formula for the degree-one inverse-conjugation homotopy component. -/
@[simp]
theorem inverseConjugationHomotopy1_apply {K : Type uK} {A : Type uA} (g : K) (c : K → A) :
    inverseConjugationHomotopy1 g c = c g :=
  by simp [inverseConjugationHomotopy1]

/-- The degree-two component of the bar homotopy for inverse conjugation. -/
def inverseConjugationHomotopy2 {K : Type uK} [Group K] {A : Type uA} [Sub A]
    (g : K) (c : K × K → A) : K → A :=
  fun n => c (g, g⁻¹ * n * g) - c (n, g)

/-- The defining formula for the degree-two inverse-conjugation homotopy component. -/
@[simp]
theorem inverseConjugationHomotopy2_apply {K : Type uK} [Group K] {A : Type uA} [Sub A]
    (g : K) (c : K × K → A) (n : K) :
    inverseConjugationHomotopy2 g c n = c (g, g⁻¹ * n * g) - c (n, g) :=
  by simp [inverseConjugationHomotopy2]

/-- The degree-two inverse-conjugation homotopy preserves continuity. -/
theorem continuous_inverseConjugationHomotopy2 {K : Type uK} [Group K]
    [TopologicalSpace K] [SeparatelyContinuousMul K] {A : Type uA} [Sub A]
    [TopologicalSpace A] [ContinuousSub A] (g : K) {c : K × K → A}
    (hc : Continuous c) : Continuous (inverseConjugationHomotopy2 g c) :=
  (hc.comp (continuous_const.prodMk
    ((continuous_mul_const g).comp (continuous_const_mul g⁻¹)))).sub
    (hc.comp (continuous_id.prodMk continuous_const))

/-- The degree-one algebraic cochain-homotopy identity for inverse conjugation. -/
theorem inverseConjugationCochainHomotopy1 {K : Type uK} [Group K]
    {A : Type uA} [AddCommGroup A] [DistribSMul K A] (g : K) (c : K → A) :
    cochainsMap1 (MulAut.conj g⁻¹ : K →* K) (DistribSMul.toAddMonoidHom A g) c - c =
      d0 K A (inverseConjugationHomotopy1 g c) +
        inverseConjugationHomotopy2 g (d1 K A c) := by
  ext n
  simp only [Pi.sub_apply, Pi.add_apply, cochainsMap1_apply, d0_apply, d1_apply,
    inverseConjugationHomotopy1_apply, inverseConjugationHomotopy2_apply,
    DistribSMul.toAddMonoidHom_apply]
  simp only [MonoidHom.coe_ofClass, MulAut.conj_apply, inv_inv]
  have hmul : g * (g⁻¹ * n * g) = n * g := by
    simp [mul_assoc]
  rw [hmul]
  simp only [sub_eq_add_neg]
  abel_nf

/-- The degree-two component of the bar homotopy for an algebraic inverse conjugation, for a
degree-two cocycle. -/
theorem inverseConjugationCochainHomotopy2_of_isCocycle {K : Type uK} [Group K]
    {A : Type uA} [AddCommGroup A] [DistribSMul K A] (g : K) (c : K × K → A)
    (hc : groupCohomology.IsCocycle₂ c) :
    cochainsMap2 (MulAut.conj g⁻¹ : K →* K) (DistribSMul.toAddMonoidHom A g) c - c =
      d1 K A (inverseConjugationHomotopy2 g c) := by
  apply funext
  rintro ⟨n, k⟩
  simp only [Pi.sub_apply, cochainsMap2_apply, d1_apply, inverseConjugationHomotopy2_apply,
    DistribSMul.toAddMonoidHom_apply]
  simp only [MonoidHom.coe_ofClass, MulAut.conj_apply, inv_inv]
  have hmul : g * (g⁻¹ * n * g) = n * g := by
    simp [mul_assoc]
  have hmul' : g * (g⁻¹ * k * g) = k * g := by
    simp [mul_assoc]
  have hconjmul : (g⁻¹ * n * g) * (g⁻¹ * k * g) = g⁻¹ * (n * k) * g := by
    simp [mul_assoc]
  have h₁ := hc g (g⁻¹ * n * g) (g⁻¹ * k * g)
  have h₂ := hc n g (g⁻¹ * k * g)
  have h₃ := hc n k g
  simp only [hmul, hmul', hconjmul] at h₁ h₂ h₃
  have h₁' : g • c (g⁻¹ * n * g, g⁻¹ * k * g) =
      c (n * g, g⁻¹ * k * g) + c (g, g⁻¹ * n * g) - c (g, g⁻¹ * (n * k) * g) := by
    apply (eq_sub_iff_add_eq).2
    simpa [add_comm] using h₁.symm
  have h₂' : n • c (g, g⁻¹ * k * g) =
      c (n * g, g⁻¹ * k * g) + c (n, g) - c (n, k * g) := by
    apply (eq_sub_iff_add_eq).2
    simpa [add_comm] using h₂.symm
  have h₃' : n • c (k, g) =
      c (n * k, g) + c (n, k) - c (n, k * g) := by
    apply (eq_sub_iff_add_eq).2
    simpa [add_comm] using h₃.symm
  rw [h₁']
  simp only [smul_add, smul_neg, sub_eq_add_neg]
  rw [h₂', h₃']
  simp only [sub_eq_add_neg, add_assoc]
  abel

section Conjugation

variable (G : Type uG) [Group G] [TopologicalSpace G] [ContinuousMul G]
  (M : Type uM) [AddCommGroup M] [TopologicalSpace M] [IsTopologicalAddGroup M]
  [DistribMulAction G M] [ContinuousSMul G M]
  (H : Type uH) [Monoid H] [TopologicalSpace H] [ContinuousMul H]
  (N : Type uN) [AddCommGroup N] [TopologicalSpace N] [IsTopologicalAddGroup N]
  [DistribMulAction H N] [ContinuousSMul H N]

/-- Conjugating the group map of a compatible pair and composing its coefficient map with the
same group element's action leaves the map on explicit `H²` unchanged: the degree-two counterpart
of `explicitMap1_eq_of_conj`. On cocycles the two maps differ by the differential of the pullback of
`inverseConjugationHomotopy2`. -/
theorem explicitMap2_eq_of_conj
    (φ ψ : H →ₜ* G) (f q : M →+ N) (hf : Continuous f) (hq : Continuous q)
    (hφ : ∀ (h : H) (m : M), f (φ h • m) = h • f m)
    (hψ : ∀ (h : H) (m : M), q (ψ h • m) = h • q m)
    (g : G) (hconj : ∀ h, ψ h = g⁻¹ * φ h * g) (hqf : ∀ m, q m = f (g • m)) :
    explicitMap2 G M H N ψ q hq hψ = explicitMap2 G M H N φ f hf hφ := by
  refine AddMonoidHom.ext fun x ↦ ?_
  induction x using QuotientAddGroup.induction_on with
  | _ c =>
    obtain ⟨hcont, hc⟩ := mem_Z2_iff.1 c.property
    rw [explicitMap2_mk, explicitMap2_mk, H2pi_eq_iff]
    refine mem_B2_iff.2 ⟨fun h ↦ f (inverseConjugationHomotopy2 g (c : G × G → M) (φ h)),
      hf.comp ((continuous_inverseConjugationHomotopy2 g hcont).comp φ.continuous), ?_⟩
    funext ⟨h, k⟩
    have key := congrArg f
      (congrFun (inverseConjugationCochainHomotopy2_of_isCocycle g (c : G × G → M) hc) (φ h, φ k))
    simp only [Pi.sub_apply, cochainsMap2_apply, d1_apply, DistribSMul.toAddMonoidHom_apply,
      MonoidHom.coe_ofClass, MulAut.conj_apply, inv_inv, map_sub, map_add, hφ] at key
    simp only [Pi.sub_apply, cocyclesMap2_apply, d1_apply, hqf, hconj, map_mul, key]

end Conjugation

/-- Conjugation by `g`, with the coefficient action of `g`, on explicit `H¹`. -/
noncomputable def explicitConj1 (N : Subgroup G) [N.Normal] (g : G) : H1 N M →+ H1 N M :=
  explicitMap1 N M N M (inverseConjugationHom N g) (DistribSMul.toAddMonoidHom M g)
    ((continuous_const_smul g).congr fun _ => rfl) (inverseConjugationHom_smul N g)

/-- The conjugation/coefficient action on explicit first cohomology, defined by
`explicitConj1`. -/
noncomputable instance (N : Subgroup G) [N.Normal] : SMul G (H1 N M) where
  smul g := explicitConj1 (M := M) N g

/-- The installed scalar action is the map `explicitConj1`. -/
@[simp]
theorem explicitConj1_apply_eq_smul (N : Subgroup G) [N.Normal] (g : G) (x : H1 N M) :
    explicitConj1 N g x = g • x :=
  rfl

/-- The representative formula for `explicitConj1`. -/
@[simp]
theorem smul_mk (N : Subgroup G) [N.Normal] (g : G) (c : Z1 N M) :
    g • (c : H1 N M) =
      (cocyclesMap1 N M N M (inverseConjugationHom N g)
        (DistribSMul.toAddMonoidHom M g) ((continuous_const_smul g).congr fun _ => rfl)
        (inverseConjugationHom_smul N g) c : H1 N M) :=
  by
    -- The installed scalar action is definitionally `explicitConj1`; expose that map before
    -- applying the generic representative theorem.
    change explicitConj1 N g (c : H1 N M) = _
    exact explicitMap1_mk N M N M _ _ _ _ c

omit [ContinuousSMul G M] in
/-- The degree-one bar-homotopy identity for inverse conjugation on continuous cocycles. -/
theorem inverseConjugationHomotopy1_spec [ContinuousConstSMul G M] (N : Subgroup G) [N.Normal]
    (g : N) (c : Z1 N M) :
    d0 N M (inverseConjugationHomotopy1 g c) =
      (cocyclesMap1 N M N M (inverseConjugationHom N (g : G))
        (DistribSMul.toAddMonoidHom M (g : G))
        ((continuous_const_smul (g : G)).congr fun _ => by
          simp only [DistribSMul.toAddMonoidHom_apply])
        (inverseConjugationHom_smul N (g : G)) c : N → M) - (c : N → M) := by
  have hc := d1_apply_eq_zero_iff.2 (mem_Z1_iff.1 c.property).2
  have hconj :
      (inverseConjugationHom N (g : G) : N →* N) =
        (MulAut.conj (g⁻¹) : MulAut N) := by
    ext n
    simp [inverseConjugationHom_apply]
  have h := inverseConjugationCochainHomotopy1 (K := N) (A := M) g (c : N → M)
  rw [← hconj, hc] at h
  ext n
  simpa only [Pi.sub_apply, Pi.add_apply, cochainsMap1_apply, cocyclesMap1_apply,
    inverseConjugationHomotopy2_apply, Pi.zero_apply, sub_self, add_zero,
    DistribSMul.toAddMonoidHom_apply, Subgroup.smul_def,
    MonoidHom.coe_ofClass] using congrFun h.symm n

omit [ContinuousSMul G M] in
/-- The degree-two bar-homotopy identity for inverse conjugation on continuous cocycles. -/
theorem inverseConjugationHomotopy2_spec (N : Subgroup G) [N.Normal] (g : N) (c : Z2 N M) :
    cochainsMap2 (inverseConjugationHom N (g : G) : N →* N)
        (DistribSMul.toAddMonoidHom M (g : G)) c - c =
      d1 N M (inverseConjugationHomotopy2 g c) := by
  have hconj :
      (inverseConjugationHom N (g : G) : N →* N) =
        (MulAut.conj (g⁻¹) : MulAut N) := by
    ext n
    simp [inverseConjugationHom_apply]
  have h := inverseConjugationCochainHomotopy2_of_isCocycle (K := N) (A := M) g (c : N × N → M)
      (mem_Z2_iff.1 c.property).2
  rw [← hconj] at h
  ext ⟨n, k⟩
  simpa only [Pi.sub_apply, cochainsMap2_apply, DistribSMul.toAddMonoidHom_apply,
    Subgroup.smul_def] using congrFun h (n, k)

/-- Conjugation by the identity gives the identity map on explicit `H¹`. -/
@[simp]
theorem explicitConj1_one (N : Subgroup G) [N.Normal] :
    explicitConj1 (M := M) N 1 = AddMonoidHom.id _ := by
  unfold explicitConj1
  have hφ : inverseConjugationHom N 1 = ContinuousMonoidHom.id N :=
    inverseConjugationHom_one N
  have hf : DistribSMul.toAddMonoidHom.{uG, uM} M (1 : G) = AddMonoidHom.id M := by
    ext m
    simp
  have hcont : Continuous (DistribSMul.toAddMonoidHom M (1 : G)) := by
    exact (continuous_const_smul 1).congr fun _ => rfl
  have hmap := explicitMap1_congr_of_eq (G := N) (M := M) (H := N) (N := M)
    (φ := inverseConjugationHom N (1 : G)) (ψ := ContinuousMonoidHom.id N)
    (f := DistribSMul.toAddMonoidHom M (1 : G)) (q := AddMonoidHom.id M)
    (hf := hcont) (hq := continuous_id) (hφ := inverseConjugationHom_smul N 1)
    (hψ := fun _ _ => rfl) (hφeq := hφ) (hfeq := hf)
  exact hmap.trans (explicitMap1_id N M (fun _ _ => rfl))

/-- Successive conjugations compose in the order dictated by the left `G`-action. -/
@[simp]
theorem explicitConj1_mul (N : Subgroup G) [N.Normal] (g h : G) :
    explicitConj1 (M := M) N (g * h) =
      (explicitConj1 (M := M) N g).comp (explicitConj1 (M := M) N h) := by
  unfold explicitConj1
  have hφ : inverseConjugationHom N (g * h) =
      (inverseConjugationHom N h).comp (inverseConjugationHom N g) :=
    inverseConjugationHom_mul N g h
  have hf : DistribSMul.toAddMonoidHom M (g * h) =
      (DistribSMul.toAddMonoidHom M g).comp (DistribSMul.toAddMonoidHom M h) := by
    ext m
    simp [mul_smul]
  have hcomp := (inverseConjugationHom N h).comp_map_smul (inverseConjugationHom N g)
    (DistribSMul.toAddMonoidHom M h) (DistribSMul.toAddMonoidHom M g)
    (inverseConjugationHom_smul N h) (inverseConjugationHom_smul N g)
  have hcontg : Continuous (DistribSMul.toAddMonoidHom M g) := by
    exact (continuous_const_smul g).congr fun _ => rfl
  have hconth : Continuous (DistribSMul.toAddMonoidHom M h) := by
    exact (continuous_const_smul h).congr fun _ => rfl
  have hcontgh : Continuous (DistribSMul.toAddMonoidHom M (g * h)) := by
    exact (continuous_const_smul (g * h)).congr fun _ => rfl
  have hmap := explicitMap1_congr_of_eq (G := N) (M := M) (H := N) (N := M)
    (φ := inverseConjugationHom N (g * h))
    (ψ := (inverseConjugationHom N h).comp (inverseConjugationHom N g))
    (f := DistribSMul.toAddMonoidHom M (g * h))
    (q := (DistribSMul.toAddMonoidHom M g).comp (DistribSMul.toAddMonoidHom M h))
    (hf := hcontgh) (hq := hcontg.comp hconth)
    (hφ := inverseConjugationHom_smul N (g * h)) (hψ := hcomp)
    (hφeq := hφ) (hfeq := hf)
  exact hmap.trans (explicitMap1_comp N M N M (inverseConjugationHom N h)
      (DistribSMul.toAddMonoidHom M h) hconth
      (inverseConjugationHom_smul N h) N M (inverseConjugationHom N g)
      (DistribSMul.toAddMonoidHom M g) hcontg
      (inverseConjugationHom_smul N g) hcomp)

/-- The conjugation/coefficient action on explicit first cohomology satisfies the group action
laws. -/
noncomputable instance (N : Subgroup G) [N.Normal] : MulAction G (H1 N M) where
  one_smul x := by
    -- The `SMul` instance is defined by the explicit map, so this is its identity law.
    change explicitConj1 (M := M) N 1 x = x
    rw [explicitConj1_one]
    rfl
  mul_smul g h x := by
    -- Likewise, the action law is the composition law for the compatible pairs.
    change explicitConj1 (M := M) N (g * h) x =
      explicitConj1 (M := M) N g (explicitConj1 (M := M) N h x)
    rw [explicitConj1_mul]
    rfl

/-- The conjugation/coefficient action on explicit first cohomology is additive. -/
noncomputable instance (N : Subgroup G) [N.Normal] : DistribMulAction G (H1 N M) where
  smul_zero g := by rw [← explicitConj1_apply_eq_smul, map_zero]
  smul_add g x y := by simp only [← explicitConj1_apply_eq_smul, map_add]

/-- An element of the subgroup acts trivially on its explicit first cohomology.

This is the inner-automorphism triviality of Milne, *Arithmetic Duality Theorems*,
Proposition 0.15. -/
theorem explicitConj1_eq_id_of_mem (N : Subgroup G) [N.Normal] (g : N) :
    explicitConj1 (M := M) N (g : G) = AddMonoidHom.id _ := by
  unfold explicitConj1
  have hmap := explicitMap1_eq_of_conj N M N M
    (ContinuousMonoidHom.id N) (inverseConjugationHom N (g : G))
    (AddMonoidHom.id M) (DistribSMul.toAddMonoidHom M (g : G)) continuous_id
    (fun _ _ => rfl) g
    (fun n => by ext; simp [inverseConjugationHom_apply]) (fun _ => rfl)
  exact hmap.trans (explicitMap1_id N M (fun _ _ => rfl))

/-- An element of the subgroup acts trivially on explicit first cohomology. -/
@[simp]
theorem smul_eq_self_of_mem (N : Subgroup G) [N.Normal] (g : N) (x : H1 N M) :
    (g : G) • x = x := by
  -- The installed scalar action is definitionally `explicitConj1`; expose it to use the map-level
  -- inner-triviality theorem.
  change explicitConj1 (M := M) N (g : G) x = x
  rw [explicitConj1_eq_id_of_mem]
  rfl

/-- The conjugation action of `G ⧸ N` on `H¹(N, M)`: conjugation by `g ∈ G` depends only on the
coset of `g`, since `N` acts trivially on its own cohomology. -/
noncomputable instance instDistribMulActionQuotientH1 (N : Subgroup G) [N.Normal] :
    DistribMulAction (G ⧸ N) (H1 N M) :=
  DistribMulAction.compHom _ <| QuotientGroup.lift N (DistribMulAction.toAddMonoidEnd G (H1 N M))
    fun n hn => MonoidHom.mem_ker.2 <| AddMonoidHom.ext fun x => smul_eq_self_of_mem N ⟨n, hn⟩ x

/-- The class of `g` in `G ⧸ N` acts on `H¹(N, M)` as `g` does. -/
@[simp]
theorem quotientMk_smul_H1 (N : Subgroup G) [N.Normal] (g : G) (x : H1 N M) :
    (g : G ⧸ N) • x = g • x :=
  (rfl)

/-- **Coefficient maps intertwine conjugation up to a twist.** If a continuous `N`-equivariant
coefficient map `f : M → M'` satisfies `f (g • m) = k • g • f m`, then the map it induces on
`H¹(N, -)` satisfies the same relation with the conjugation action of `g`. For `k = 1` this says
that a `G`-equivariant coefficient map induces a `G`-equivariant map on `H¹(N, -)`. -/
theorem explicitCoeff1_smul_of_map_smul {M' : Type uA} [AddCommGroup M'] [TopologicalSpace M']
    [IsTopologicalAddGroup M'] [DistribMulAction G M'] [ContinuousSMul G M']
    (N : Subgroup G) [N.Normal] (f : M →+[N] M') (hf : Continuous f) (g : G) (k : ℕ)
    (hg : ∀ m : M, f (g • m) = k • g • f m) (x : H1 N M) :
    explicitCoeff1 N M f hf (g • x) = k • g • explicitCoeff1 N M f hf x := by
  induction x using QuotientAddGroup.induction_on with
  | _ c =>
    rw [smul_mk, explicitCoeff1_mk, explicitCoeff1_mk, smul_mk, ← QuotientAddGroup.mk_nsmul]
    congr 1
    ext h
    -- The coefficient leg of `explicitCoeff1_mk` is stated through `f.toMulActionHom`, so the
    -- pointwise formulas are applied as terms rather than by rewriting under that proof.
    rw [AddSubgroup.coe_nsmul, Pi.smul_apply]
    refine (cocyclesMap1_apply _ _ _ _ _ _ _ _ _ h).trans ?_
    refine Eq.trans ?_ (congrArg (k • ·) (cocyclesMap1_apply _ _ _ _ _ _ _ _ _ h)).symm
    refine Eq.trans ?_ (congrArg (fun m => k • DistribSMul.toAddMonoidHom M' g m)
      (cocyclesMap1_apply _ _ _ _ _ _ _ _ _ _)).symm
    rw [cocyclesMap1_apply]
    exact hg _

/-- `h1SubgroupOfEquiv` respects conjugation by elements of `U`. -/
@[simp]
theorem h1SubgroupOfEquiv_smul (N : Subgroup G) [N.Normal] {U : Subgroup G}
    (hNU : N ≤ U) (u : U) (x : H1 (N.subgroupOf U) M) :
    h1SubgroupOfEquiv G M N hNU (u • x) = (u : G) • h1SubgroupOfEquiv G M N hNU x := by
  induction x using QuotientAddGroup.induction_on with
  | _ c =>
    simp only [smul_mk, h1SubgroupOfEquiv_mk]
    refine congrArg _ (Subtype.ext (funext fun n => ?_))
    have hn : inverseConjugationHom (N.subgroupOf U) u
          ((subgroupOfContinuousMulEquivOfLe hNU).symm n) =
        (subgroupOfContinuousMulEquivOfLe hNU).symm (inverseConjugationHom N (u : G) n) := by
      ext
      simp [inverseConjugationHom_apply]
    simp only [cocyclesMap1_apply, ContinuousMulEquiv.coe_toContinuousMonoidHom, hn,
      AddMonoidHom.id_apply, DistribSMul.toAddMonoidHom_apply, Subgroup.smul_def]

end

end TauCeti.ContCohomology
