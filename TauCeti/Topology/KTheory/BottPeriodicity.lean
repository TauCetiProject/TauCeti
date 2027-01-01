/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Topology.KTheory.Sphere
public import TauCeti.Topology.VectorBundle.FiniteRank.Atlas.Laurent.InnerBundle
import TauCeti.Topology.VectorBundle.FiniteRank.Atlas.Clutching.CompanionPencil
import TauCeti.Topology.VectorBundle.FiniteRank.Atlas.Clutching.LinearPencil

/-!
# Complex Bott periodicity

Let `X` be a compact Hausdorff space and `S² = ℂ ∪ {∞}` the Riemann sphere, and let `β = [L] - 1` in
`K⁰(S²)` be the Bott class (`TauCeti.TopologicalKZero.sphereBottClass`). This file proves that
`(a, b) ↦ π₁* a + π₁* b · π₂* β` is an isomorphism from `K⁰(X) ⊕ K⁰(X)` to `K⁰(X × S²)`. Since
`β² = 0`, this is an isomorphism of rings from the dual numbers `K⁰(X)[ε]`, in which `ε² = 0`, to
`K⁰(X × S²)`, with `ε ↦ π₂* β` (`TauCeti.TopologicalKZero.bottEquiv`). The Hausdorff condition is
used only through regularity.

The proof is the elementary one of Atiyah and Bott. Write `[E, φ]` for the class of the bundle over
`X × S²` clutched from a bundle `E` over `X` by an automorphism `φ` over `X × S¹`.

* Multiplying a clutching function by the coordinate `z` of the circle tensors the bundle with `L`,
  so `[E, zᵏ] = π₁*[E] (1 + k π₂* β)`.
* A linear pencil `z a + b` splits `E` as `V ⊕ W` and can be replaced by `z` on `V` and `1` on `W`,
  so `[E, zᵏ (z a + b)] = π₁*[E] (1 + k π₂* β) + π₁*[V] π₂* β`.
* Every bundle over `X × S²` is clutched, up to homotopy, by `z⁻ᵐ p(z)` for a polynomial `p`. Up to
  summands clutched by `z⁻ᵐ`, the companion pencil replaces `p` by a linear pencil. So the map is
  surjective.
* The class in `K⁰(X)` of the inner bundle of a polynomial clutching function depends only on its
  homotopy class
  (`TauCeti.TopologicalKZero.of_companionPencilInner_eq_of_finiteRankAtlasHomotopic`). This recovers
  the bundle `E` from the clutching function `diag(z, 1)` on `E ⊕ W`, so the map is injective.

## Main definitions

* `TauCeti.TopologicalKZero.bottEquiv`: the isomorphism `K⁰(X)[ε] ≃+* K⁰(X × S²)`.

## Main results

* `TauCeti.TopologicalKZero.bottEquiv_apply`: the formula for the isomorphism.
* `TauCeti.TopologicalKZero.fst_bottEquiv_symm`: the first component of the inverse is the
  restriction to `X × {y}`, for any point `y` of the sphere.
* `TauCeti.TopologicalKZero.rankHom_bottEquiv`: compatibility with ranks.
* `TauCeti.TopologicalKZero.pullback_bottEquiv`: naturality in `X`.
* `TauCeti.TopologicalKZero.bottEquiv_symm_of_sphereClutchingFunctor_polynomialEnd`: the inverse on
  the class of the bundle clutched by `zᵏ p(z)`. Its second component is `k [E] + [V]`, where `V` is
  the inner bundle of `p`.

## References

* M. F. Atiyah and R. Bott, *On the periodicity theorem for complex vector bundles*, Acta Math. 112
  (1964), 229–247.
* M. F. Atiyah, *K-Theory*, W. A. Benjamin (1967), Chapter II, §2.2.
* A. Hatcher, *Vector Bundles and K-Theory*, version 2.2 (2017), §2.1.
-/

public section

open CategoryTheory CategoryTheory.Limits DualNumber OnePoint Polynomial

namespace TauCeti

open FiniteRankAtlas

namespace TopologicalKZero

universe u v

variable {X : Type u} [TopologicalSpace X]

/-! ### The Bott homomorphism -/

variable (X) in
/-- The ring homomorphism `K⁰(X)[ε] → K⁰(X × S²)` that is the pullback on `K⁰(X)` and sends `ε` to
the pullback of the Bott class. -/
private noncomputable def bottHom :
    (TopologicalKZero ℂ X)[ε] →+* TopologicalKZero ℂ (X × OnePoint ℂ) :=
  (DualNumber.lift (R := ℤ)
    ⟨((pullbackRingHom ℂ .fst).toIntAlgHom, pullback ℂ .snd sphereBottClass),
      by rw [← pullback_mul, sphereBottClass_mul_self, map_zero], fun _ ↦ .all _ _⟩).toRingHom

private theorem bottHom_apply (a : (TopologicalKZero ℂ X)[ε]) :
    bottHom X a = pullback ℂ .fst a.fst + pullback ℂ .fst a.snd * pullback ℂ .snd sphereBottClass :=
  (DualNumber.lift_apply_apply _ a).trans (by simp)

/-- The pullback of the Bott class vanishes over `X × {y}`, so restriction to `X × {y}` is the first
component. -/
private theorem pullback_prodMk_bottHom (y : OnePoint ℂ) (a : (TopologicalKZero ℂ X)[ε]) :
    pullback ℂ (.prodMk (.id X) (.const X y)) (bottHom X a) = a.fst := by
  have h : pullback ℂ (.const X y) sphereBottClass = 0 := by
    -- The constant map factors through a point.
    have h : pullback ℂ (.const Unit y) sphereBottClass = 0 :=
      mem_reduced_iff_pullback_eq_zero.1 (by simp)
    have := congrArg (pullback ℂ (.const X ())) h
    rwa [pullback_pullback, map_zero] at this
  have h₁ : (ContinuousMap.fst : C(X × OnePoint ℂ, X)).comp (.prodMk (.id X) (.const X y)) =
    .id X := rfl
  have h₂ : (ContinuousMap.snd : C(X × OnePoint ℂ, OnePoint ℂ)).comp
    (.prodMk (.id X) (.const X y)) = .const X y := rfl
  simp [bottHom_apply, pullback_mul, pullback_pullback, h₁, h₂, h, pullback_id]

/-! ### Classes of clutched bundles -/

section Clutching

variable [ParacompactSpace X] [RegularSpace X]

/-- The class of the bundle over `X × S²` clutched from `E` by `zᵏ` is `π₁*[E] (1 + k π₂* β)`. -/
theorem of_sphereClutchingFunctor_circlePowIso (E : FiniteRankAtlas ℂ X) (k : ℤ) :
    SplitK0.of ((sphereClutchingFunctor ℂ X).obj ⟨E, E, circlePowIso _ k⟩) =
      pullback ℂ .fst (SplitK0.of E) * (1 + k • pullback ℂ .snd sphereBottClass) := by
  have hβ : pullback ℂ (ContinuousMap.snd : C(X × OnePoint ℂ, _)) sphereBottClass *
      pullback ℂ .snd sphereBottClass = 0 := by
    rw [← pullback_mul, sphereBottClass_mul_self, map_zero]
  have h (k : ℤ) : SplitK0.of ((sphereClutchingFunctor ℂ X).obj ⟨E, E, circlePowIso _ (k + 1)⟩) =
      SplitK0.of ((sphereClutchingFunctor ℂ X).obj ⟨E, E, circlePowIso _ k⟩) *
        (1 + pullback ℂ .snd sphereBottClass) := by
    obtain ⟨e⟩ := nonempty_sphereClutchingFunctor_obj_trans_circlePowIso_one_iso
      (circlePowIso (E.pullback (ContinuousMap.fst : C(X × Circle, X))) k)
    -- The clutching functions are automorphisms of `E.pullback fst`, which is
    -- `(pullbackFunctor ℂ fst).obj E` only after unfolding, so `circlePowIso_trans` is applied as a
    -- term.
    refine (congrArg (fun ψ ↦ SplitK0.of ((sphereClutchingFunctor ℂ X).obj ⟨E, E, ψ⟩))
      (circlePowIso_trans (E.pullback .fst) k 1)).symm.trans ((SplitK0.of_congr e).trans ?_)
    rw [of_tensor, ← pullback_of, sphereBottClass_def, map_sub, pullback_one,
      add_sub_cancel]
    -- The pullback of a bundle along `snd` and its image under `pullbackFunctor` are the same.
    rfl
  induction k with
  | zero =>
    obtain ⟨e⟩ := nonempty_prodClutchingFunctor_obj_refl_iso (sq := isPushout_prod_disc X)
      (hm := isClosedEmbedding_circleToClosedBall zero_lt_one) E
    rw [circlePowIso_zero, SplitK0.of_congr e, pullback_of, zero_smul, add_zero, mul_one]
  | succ k ih =>
    rw [h, ih]
    simp only [zsmul_eq_mul]
    push_cast
    linear_combination (k * pullback ℂ .fst (SplitK0.of E)) * hβ
  | pred k ih =>
    have h' := h (-k - 1)
    rw [sub_add_cancel, ih] at h'
    simp only [zsmul_eq_mul] at h' ⊢
    push_cast at h' ⊢
    -- The inverse of `1 + β` is `1 - β`.
    linear_combination (SplitK0.of ((sphereClutchingFunctor ℂ X).obj ⟨E, E, circlePowIso _ _⟩) +
      k * pullback ℂ .fst (SplitK0.of E)) * hβ - (1 - pullback ℂ .snd sphereBottClass) * h'

/-- **The class of the bundle clutched by a linear pencil.** The class of the bundle clutched by
`zᵏ (z a + b)` from `E` to `F` is `π₁*[E] (1 + k π₂* β) + π₁*[V] π₂* β`, where `V` is the inner
spectral subbundle of the pencil. -/
theorem of_sphereClutchingFunctor_linearPencil [IsIdempotentComplete (FiniteRankAtlas ℂ X)]
    {E F : FiniteRankAtlas ℂ X} (a b : E ⟶ F) [IsIso (linearPencilHom a b)]
    {φ : E.pullback (ContinuousMap.fst : C(X × Circle, X)) ≅ F.pullback .fst}
    (hφ : φ.hom = linearPencilHom a b) (k : ℤ) :
    SplitK0.of ((sphereClutchingFunctor ℂ X).obj ⟨E, F, φ ≪≫ circlePowIso _ k⟩) =
      pullback ℂ .fst (SplitK0.of E) * (1 + k • pullback ℂ .snd sphereBottClass) +
        pullback ℂ .fst (SplitK0.of (linearPencilInner a b)) *
          pullback ℂ .snd sphereBottClass := by
  obtain ⟨e⟩ := nonempty_sphereClutchingFunctor_obj_linearPencil_iso_biprod a b hφ k
  rw [SplitK0.of_congr e, SplitK0.of_biprod, of_sphereClutchingFunctor_circlePowIso,
    of_sphereClutchingFunctor_circlePowIso,
    SplitK0.of_congr (spectralSplitting (spectrumAvoids_pencilOperator a b)), SplitK0.of_biprod,
    map_add, add_smul, one_smul]
  ring

/-- **The class of the bundle clutched by a polynomial.** If `p` has degree at most `d` and `p(z)`
is an automorphism `φ`, the class of the bundle clutched by `zᵏ p(z)` is
`π₁*[E] (1 + k π₂* β) + π₁*[V] π₂* β`, where `V` is the inner bundle of `p`. -/
theorem of_sphereClutchingFunctor_polynomialEnd [IsIdempotentComplete (FiniteRankAtlas ℂ X)]
    {E : FiniteRankAtlas ℂ X} {d : ℕ} {b : Bicone fun _ : Fin (d + 1) ↦ E} (hb : b.IsBilimit)
    {p : (End E)[X]} (hp : p.natDegree ≤ d) [hb' : IsIso (companionPencilHom hb p)]
    {φ : E.pullback (ContinuousMap.fst : C(X × Circle, X)) ≅ E.pullback .fst}
    (hφ : φ.hom = (polynomialEnd E p).asHom) (k : ℤ) :
    SplitK0.of ((sphereClutchingFunctor ℂ X).obj ⟨E, E, φ ≪≫ circlePowIso _ k⟩) =
      pullback ℂ .fst (SplitK0.of E) * (1 + k • pullback ℂ .snd sphereBottClass) +
        pullback ℂ .fst (SplitK0.of (companionPencilInner hb p)) *
          pullback ℂ .snd sphereBottClass := by
  -- The companion pencil clutches the sum of this bundle and `d` copies of that clutched by `zᵏ`.
  obtain ⟨e⟩ := nonempty_prodClutchingFunctor_obj_companionPencil_iso
    (sq := OnePoint.isPushout_prod_disc X)
    (hm := isClosedEmbedding_circleToClosedBall zero_lt_one) hb hp hφ
    (asIso_hom (companionPencilHom hb p)) k
  have hψ := (asIso_hom (companionPencilHom hb p)).trans
    (companionPencilHom_eq_linearPencilHom hb p)
  have : IsIso (linearPencilHom _ _) := companionPencilHom_eq_linearPencilHom hb p ▸ hb'
  have h₁ := of_sphereClutchingFunctor_linearPencil _ _ hψ k
  have h₂ : (SplitK0.of b.pt : TopologicalKZero ℂ X) = (d + 1) • SplitK0.of E := by
    rw [SplitK0.of_congr (biproduct.uniqueUpToIso _ hb), SplitK0.of_biproduct]
    simp
  have h₃ := (SplitK0.of_congr e).symm.trans h₁
  rw [SplitK0.of_biprod, SplitK0.of_biproduct, of_sphereClutchingFunctor_circlePowIso, h₂,
    map_nsmul] at h₃
  refine (eq_sub_of_add_eq h₃).trans ?_
  rw [companionPencilInner_eq_linearPencilInner]
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  push_cast
  ring

end Clutching

/-! ### Classes of inner bundles -/

section InnerBundle

variable {E : FiniteRankAtlas ℂ X} {d m n : ℕ} {b : Bicone fun _ : Fin (d + 1) ↦ E}
  {c : Bicone fun _ : Fin (n + 1) ↦ E} {p : (End E)[X]}

section

variable [IsIdempotentComplete (FiniteRankAtlas ℂ X)]

/-- The class of the inner bundle of a polynomial does not depend on the degree bound. -/
theorem of_companionPencilInner_eq_of_le (hp : p.natDegree ≤ d) (hn : d ≤ n) (hb : b.IsBilimit)
    (hc : c.IsBilimit) [hb' : IsIso (companionPencilHom hb p)] [IsIso (companionPencilHom hc p)] :
    (SplitK0.of (companionPencilInner hc p) : TopologicalKZero ℂ X) =
      SplitK0.of (companionPencilInner hb p) := by
  induction n, hn using Nat.le_induction with
  | base => exact SplitK0.of_congr (companionPencilInnerIsoOfIso hc hb (.refl _) (by simp))
  | succ n hn ih =>
    have ha := biproduct.isBilimit fun _ : Fin (n + 1) ↦ E
    have := (isIso_companionPencilHom_iff ha (hp.trans hn)).2
      ((isIso_companionPencilHom_iff hb hp).1 hb')
    obtain ⟨e⟩ := nonempty_companionPencilInner_succ_iso hc ha (hp.trans hn)
    rw [SplitK0.of_congr e, ih ha]

/-- Multiplying a polynomial by `Xᵐ` adds `m` copies of `E` to the class of its inner bundle. -/
theorem of_companionPencilInner_X_pow_mul (hp : p.natDegree ≤ d) (hn : m + d ≤ n)
    (hb : b.IsBilimit) (hc : c.IsBilimit) [IsIso (companionPencilHom hb p)]
    [hc' : IsIso (companionPencilHom hc (Polynomial.X ^ m * p))] :
    (SplitK0.of (companionPencilInner hc (Polynomial.X ^ m * p)) : TopologicalKZero ℂ X) =
      m • SplitK0.of E + SplitK0.of (companionPencilInner hb p) := by
  induction m generalizing n with
  | zero =>
    have : IsIso (companionPencilHom hc p) := by simpa using hc'
    simp only [pow_zero, one_mul, zero_smul, zero_add]
    exact of_companionPencilInner_eq_of_le hp (by omega) hb hc
  | succ m ih =>
    obtain _ | n := n
    · omega
    have ha := biproduct.isBilimit fun _ : Fin (n + 1) ↦ E
    have hn' : m + d ≤ n := by omega
    have := isIso_companionPencilHom_X_pow_mul hb ha hp hn'
    have : IsIso (companionPencilHom hc (Polynomial.X * (Polynomial.X ^ m * p))) := by
      rwa [← mul_assoc, ← pow_succ']
    obtain ⟨e⟩ := nonempty_companionPencilInner_X_mul_iso hc ha (p := Polynomial.X ^ m * p)
    simp only [pow_succ', mul_assoc]
    rw [SplitK0.of_congr e, SplitK0.of_biprod, ih hn' ha, succ_nsmul', add_assoc]

/-- The polynomial that is the variable on `S.X₁` and `1` on `S.X₃`, for a splitting of `S`, has an
inner bundle with the class of `S.X₁`. -/
private theorem of_companionPencilInner_splitting {S : ShortComplex (FiniteRankAtlas ℂ X)}
    (s : S.Splitting) {b : Bicone fun _ : Fin (1 + 1) ↦ S.X₂} (hb : b.IsBilimit)
    [IsIso (companionPencilHom hb (C (.of (S.g ≫ s.s)) + Polynomial.X * C (.of (s.r ≫ S.f))))] :
    (SplitK0.of (companionPencilInner hb
      (C (.of (S.g ≫ s.s)) + Polynomial.X * C (.of (s.r ≫ S.f)))) : TopologicalKZero ℂ X) =
        SplitK0.of S.X₁ := by
  have h (A : FiniteRankAtlas ℂ X) (k : ℕ) (hk : k ≤ 1)
      {a : Bicone fun _ : Fin (1 + 1) ↦ A} (ha : a.IsBilimit) :
      ∃ _ : IsIso (companionPencilHom ha (Polynomial.X ^ k * 1)),
        (SplitK0.of (companionPencilInner ha (Polynomial.X ^ k * 1)) : TopologicalKZero ℂ X) =
          k • SplitK0.of A := by
    have h₁ : IsIso (polynomialEnd A 1).asHom := by
      rw [map_one, End.one_asHom]
      infer_instance
    have ha₀ := biproduct.isBilimit fun _ : Fin (0 + 1) ↦ A
    have := (isIso_companionPencilHom_iff ha₀ natDegree_one.le).2 h₁
    have hi := isIso_companionPencilHom_X_pow_mul ha₀ ha natDegree_one.le hk
    exact ⟨hi, by rw [of_companionPencilInner_X_pow_mul natDegree_one.le hk ha₀ ha,
      SplitK0.of_eq_zero_of_isZero (isZero_companionPencilInner_zero ha₀ 1), add_zero]⟩
  obtain ⟨_, h₁⟩ := h S.X₁ 1 le_rfl (biproduct.isBilimit _)
  obtain ⟨_, h₃⟩ := h S.X₃ 0 zero_le_one (biproduct.isBilimit _)
  obtain ⟨e⟩ := nonempty_companionPencilInner_iso_biprod_of_splitting s (biproduct.isBilimit _) hb
    (biproduct.isBilimit _) (p₁ := Polynomial.X ^ 1 * 1) (p₃ := Polynomial.X ^ 0 * 1)
    (p₂ := C (.of (S.g ≫ s.s)) + Polynomial.X * C (.of (s.r ≫ S.f)))
    (fun k ↦ by rcases k with _ | _ | k <;> simp [coeff_X, coeff_C])
    (fun k ↦ by rcases k with _ | _ | k <;> simp [coeff_C, coeff_one])
  rw [SplitK0.of_congr e, SplitK0.of_biprod, h₁, h₃, one_smul, zero_smul, add_zero]

end

variable [CompactSpace X] [RegularSpace X]

/-- **Homotopy invariance of the inner class.** If `p₀(z)` and `p₁(z)` are homotopic through
automorphisms, the inner bundles of `p₀` and `p₁` have the same class in `K⁰(X)`. -/
theorem of_companionPencilInner_eq_of_finiteRankAtlasHomotopic {p₀ p₁ : (End E)[X]}
    (hp₀ : p₀.natDegree ≤ d) (hp₁ : p₁.natDegree ≤ d) (hb : b.IsBilimit)
    [IsIso (companionPencilHom hb p₀)] [IsIso (companionPencilHom hb p₁)]
    {σ₀ σ₁ : E.pullback (ContinuousMap.fst : C(X × Circle, X)) ≅ E.pullback .fst}
    (h₀ : σ₀.hom = (polynomialEnd E p₀).asHom) (h₁ : σ₁.hom = (polynomialEnd E p₁).asHom)
    (h : σ₀.FiniteRankAtlasHomotopic σ₁) :
    (SplitK0.of (companionPencilInner hb p₀) : TopologicalKZero ℂ X) =
      SplitK0.of (companionPencilInner hb p₁) := by
  obtain ⟨m, N, H⟩ := exists_nonempty_companionPencilInner_X_pow_mul_iso h₀ h₁ h
  let n := max N (m + d)
  have hn : m + d ≤ n := le_max_right _ _
  have hc := biproduct.isBilimit fun _ : Fin (n + 1) ↦ E
  have := isIso_companionPencilHom_X_pow_mul hb hc hp₀ hn
  have := isIso_companionPencilHom_X_pow_mul hb hc hp₁ hn
  obtain ⟨e⟩ := H n (le_max_left _ _) hc
  have he := SplitK0.of_congr e
  rw [of_companionPencilInner_X_pow_mul hp₀ hn hb hc,
    of_companionPencilInner_X_pow_mul hp₁ hn hb hc] at he
  exact add_left_cancel he

/-- If the clutching functions that are `z` on `S.X₁` and `1` on `S.X₃`, and the same for `S'`, are
homotopic up to conjugation, then `S.X₁` and `S'.X₁` have the same class. -/
private theorem of_X₁_eq_of_finiteRankAtlasHomotopic {S S' : ShortComplex (FiniteRankAtlas ℂ X)}
    (s : S.Splitting) (s' : S'.Splitting) (a : S.X₂ ≅ S'.X₂)
    {φ : S.X₂.pullback (ContinuousMap.fst : C(X × Circle, X)) ≅ S.X₂.pullback .fst}
    {φ' : S'.X₂.pullback (ContinuousMap.fst : C(X × Circle, X)) ≅ S'.X₂.pullback .fst}
    (hφ : φ.hom = linearPencilHom (s.r ≫ S.f) (S.g ≫ s.s))
    (hφ' : φ'.hom = linearPencilHom (s'.r ≫ S'.f) (S'.g ≫ s'.s))
    (h : φ.FiniteRankAtlasHomotopic ((pullbackFunctor ℂ .fst).mapIso a ≪≫ φ' ≪≫
      ((pullbackFunctor ℂ .fst).mapIso a).symm)) :
    (SplitK0.of S.X₁ : TopologicalKZero ℂ X) = SplitK0.of S'.X₁ := by
  -- Transport the second splitting to the middle term of the first.
  let T : ShortComplex (FiniteRankAtlas ℂ X) := .mk (S'.f ≫ a.inv) (a.hom ≫ S'.g) (by simp)
  let t : T.Splitting :=
    { r := a.hom ≫ s'.r
      s := s'.s ≫ a.inv
      f_r := by simp [T]
      s_g := by simp [T]
      id := by
        have := congrArg (a.hom ≫ · ≫ a.inv) s'.id
        simpa [T] using this }
  let ψ : S.X₂.pullback (ContinuousMap.fst : C(X × Circle, X)) ≅ S.X₂.pullback .fst :=
    (pullbackFunctor ℂ .fst).mapIso a ≪≫ φ' ≪≫ ((pullbackFunctor ℂ .fst).mapIso a).symm
  have hψ : ψ.hom = linearPencilHom (t.r ≫ T.f) (T.g ≫ t.s) := by
    -- By definition the outer factors of `ψ.hom` are `pullbackMap fst a.hom` and
    -- `pullbackMap fst a.inv`.
    refine (congrArg (pullbackMap .fst a.hom ≫ · ≫ pullbackMap .fst a.inv) hφ').trans ?_
    simp [T, t]
  have hb := biproduct.isBilimit fun _ : Fin (1 + 1) ↦ S.X₂
  have hd (f g : S.X₂ ⟶ S.X₂) :
      (C (.of g) + Polynomial.X * C (.of f) : (End S.X₂)[X]).natDegree ≤ 1 := by compute_degree
  have hφ₀ := hφ.trans (asHom_polynomialEnd_C_add_X_mul_C (.of (s.r ≫ S.f)) (.of (S.g ≫ s.s))).symm
  have hψ₀ := hψ.trans (asHom_polynomialEnd_C_add_X_mul_C (.of (t.r ≫ T.f)) (.of (T.g ≫ t.s))).symm
  have := (isIso_companionPencilHom_iff hb (hd _ _)).2 (by rw [← hφ₀]; infer_instance)
  have := (isIso_companionPencilHom_iff hb (hd _ _)).2 (by rw [← hψ₀]; infer_instance)
  have key := of_companionPencilInner_eq_of_finiteRankAtlasHomotopic (hd _ _) (hd _ _) hb hφ₀ hψ₀ h
  rwa [of_companionPencilInner_splitting s hb, of_companionPencilInner_splitting t hb] at key

end InnerBundle

/-! ### The periodicity theorem -/

section Periodicity

variable [CompactSpace X] [RegularSpace X]

/-- Bundles over `X` whose products with the Bott class agree in `K⁰(X × S²)` have the same
class. -/
private theorem of_eq_of_mul_sphereBottClass_eq {E F : FiniteRankAtlas ℂ X}
    (h : pullback ℂ (ContinuousMap.fst : C(X × OnePoint ℂ, X)) (SplitK0.of E) *
        pullback ℂ .snd sphereBottClass =
      pullback ℂ .fst (SplitK0.of F) * pullback ℂ .snd sphereBottClass) :
    (SplitK0.of E : TopologicalKZero ℂ X) = SplitK0.of F := by
  let L (A : FiniteRankAtlas ℂ X) := (sphereClutchingFunctor ℂ X).obj ⟨A, A, circlePowIso _ 1⟩
  have hL (A B : FiniteRankAtlas ℂ X) : (SplitK0.of (L A ⊞ B.pullback .fst) :
      TopologicalKZero ℂ (X × OnePoint ℂ)) = pullback ℂ .fst (SplitK0.of A) +
        pullback ℂ .fst (SplitK0.of A) * pullback ℂ .snd sphereBottClass +
          pullback ℂ .fst (SplitK0.of B) := by
    rw [SplitK0.of_biprod, of_sphereClutchingFunctor_circlePowIso, pullback_of, one_smul, mul_add,
      mul_one, pullback_of]
  have h' : (SplitK0.of (L E ⊞ F.pullback .fst) : TopologicalKZero ℂ (X × OnePoint ℂ)) =
      SplitK0.of (L F ⊞ E.pullback .fst) := by
    rw [hL, hL, h]
    abel
  obtain ⟨N, ⟨e⟩⟩ := of_eq_of_iff_exists_trivial.1 h'
  let G := trivial ℂ X (.const X N)
  have key (A B : FiniteRankAtlas ℂ X) : Nonempty (L A ⊞ (B ⊞ G).pullback .fst ≅
      whitneySum (L A ⊞ B.pullback .fst) (trivial ℂ (X × OnePoint ℂ) (.const _ N))) :=
    -- The pullback of `G` is literally trivial (`pullback_trivial`).
    ⟨biprod.mapIso (.refl _) ((pullbackFunctor ℂ .fst).mapBiprod B G) ≪≫
      (biprod.associator _ _ _).symm ≪≫ biprodIsoWhitneySum _ _⟩
  obtain ⟨φ, hφ, hφ₁, ⟨d⟩⟩ := exists_iso_hom_eq_linearPencilHom_biprod E (F ⊞ G)
  obtain ⟨φ', hφ', hφ₁', ⟨d'⟩⟩ := exists_iso_hom_eq_linearPencilHom_biprod F (E ⊞ G)
  obtain ⟨k⟩ := key E F
  obtain ⟨k'⟩ := key F E
  obtain ⟨a, ha⟩ := exists_finiteRankAtlasHomotopic_conj_of_prodClutchingFunctor_obj_iso
    (nullhomotopic_circleToClosedBall _) ((nullhomotopic_circleToClosedBall _).comp_left _) hφ₁ hφ₁'
    ⟨d ≪≫ k ≪≫ e ≪≫ k'.symm ≪≫ d'.symm⟩
  exact of_X₁_eq_of_finiteRankAtlasHomotopic (.ofHasBinaryBiproduct E (F ⊞ G))
    (.ofHasBinaryBiproduct F (E ⊞ G)) a hφ hφ' ha

private theorem bottHom_injective : Function.Injective (bottHom X) := by
  refine (injective_iff_map_eq_zero _).2 fun a h ↦ ?_
  have h₁ : a.fst = 0 := by
    rw [← pullback_prodMk_bottHom ∞ a, h, map_zero]
  rw [bottHom_apply, h₁, map_zero, zero_add] at h
  obtain ⟨E, F, hEF⟩ := SplitK0.exists_eq_sub a.snd
  rw [hEF, map_sub, sub_mul, sub_eq_zero] at h
  exact TrivSqZeroExt.ext h₁ (by
    rw [hEF, of_eq_of_mul_sphereBottClass_eq h, sub_self, TrivSqZeroExt.snd_zero])

private theorem bottHom_surjective : Function.Surjective (bottHom X) := by
  refine SplitK0.surjective_of_forall_of_mem_range (f := (bottHom X).toAddMonoidHom) fun D ↦ ?_
  obtain ⟨E, f, -, ⟨e⟩⟩ := exists_sliceIso_eq_refl_and_nonempty_sphereClutchingFunctor_obj_iso D
  obtain ⟨m, p, φ, hφ, h⟩ := exists_polynomialEnd_finiteRankAtlasHomotopic f
  obtain ⟨e'⟩ := nonempty_prodClutchingFunctor_obj_iso_of_finiteRankAtlasHomotopic
    (sq := OnePoint.isPushout_prod_disc X)
    (hm := isClosedEmbedding_circleToClosedBall zero_lt_one) h
  have hb := biproduct.isBilimit fun _ : Fin (p.natDegree + 1) ↦ E
  have := (isIso_companionPencilHom_iff hb le_rfl).2 (by rw [← hφ]; infer_instance)
  refine ⟨.inl (SplitK0.of E) + .inr ((-m : ℤ) • SplitK0.of E +
    SplitK0.of (companionPencilInner hb p)), ?_⟩
  refine (bottHom_apply _).trans (.trans ?_ (SplitK0.of_congr (e'.symm ≪≫ e)))
  refine .trans ?_ (of_sphereClutchingFunctor_polynomialEnd hb le_rfl hφ (-m)).symm
  simp only [TrivSqZeroExt.fst_add, TrivSqZeroExt.snd_add, TrivSqZeroExt.fst_inl,
    TrivSqZeroExt.fst_inr, TrivSqZeroExt.snd_inl, TrivSqZeroExt.snd_inr, add_zero, zero_add,
    map_add, map_zsmul, mul_add, add_mul, mul_one, smul_mul_assoc, mul_smul_comm, add_assoc]

variable (X) in
/-- **Complex Bott periodicity.** For a compact regular space `X`, the map
`a + b ε ↦ π₁* a + π₁* b · π₂* β` is an isomorphism of rings from `K⁰(X)[ε]`, whose additive group
is `K⁰(X) ⊕ K⁰(X)`, to `K⁰(X × S²)`. Here `β = [L] - 1` is the Bott class. -/
noncomputable def bottEquiv :
    (TopologicalKZero ℂ X)[ε] ≃+* TopologicalKZero ℂ (X × OnePoint ℂ) :=
  .ofBijective (bottHom X) ⟨bottHom_injective, bottHom_surjective⟩

/-- The periodicity isomorphism sends `a + b ε` to `π₁* a + π₁* b · π₂* β`. -/
theorem bottEquiv_apply (a : (TopologicalKZero ℂ X)[ε]) :
    bottEquiv X a =
      pullback ℂ .fst a.fst + pullback ℂ .fst a.snd * pullback ℂ .snd sphereBottClass :=
  -- By definition the underlying map of `bottEquiv X` is `bottHom X`.
  bottHom_apply a

/-- The periodicity isomorphism is the pullback on `K⁰(X)`. -/
@[simp] theorem bottEquiv_inl (a : TopologicalKZero ℂ X) :
    bottEquiv X (.inl a) = pullback ℂ .fst a := by
  simp [bottEquiv_apply]

/-- The periodicity isomorphism sends `b ε` to the external product of `b` and the Bott class. See
`TauCeti.TopologicalKZero.bottEquiv_smul_eps` for the `simp` form. -/
theorem bottEquiv_inr (b : TopologicalKZero ℂ X) :
    bottEquiv X (.inr b) = pullback ℂ .fst b * pullback ℂ .snd sphereBottClass := by
  simp [bottEquiv_apply]

/-- The periodicity isomorphism sends `b ε` to the external product of `b` and the Bott class. -/
@[simp] theorem bottEquiv_smul_eps (b : TopologicalKZero ℂ X) :
    bottEquiv X (b • ε) = pullback ℂ .fst b * pullback ℂ .snd sphereBottClass := by
  rw [← inr_eq_smul_eps, bottEquiv_inr]

/-- The periodicity isomorphism sends `ε` to the pullback of the Bott class. -/
@[simp] theorem bottEquiv_eps : bottEquiv X ε = pullback ℂ .snd sphereBottClass := by
  simp [bottEquiv_apply]

/-- The first component of the inverse is the restriction to `X × {y}`, for any point `y` of the
sphere. -/
theorem fst_bottEquiv_symm (y : OnePoint ℂ) (c : TopologicalKZero ℂ (X × OnePoint ℂ)) :
    ((bottEquiv X).symm c).fst = pullback ℂ (.prodMk (.id X) (.const X y)) c := by
  obtain ⟨a, rfl⟩ := (bottEquiv X).surjective c
  rw [RingEquiv.symm_apply_apply, bottEquiv_apply, ← bottHom_apply, pullback_prodMk_bottHom]

/-- The inverse sends the pullback of a class on `X` to that class. -/
@[simp] theorem bottEquiv_symm_pullback_fst (a : TopologicalKZero ℂ X) :
    (bottEquiv X).symm (pullback ℂ .fst a) = .inl a := by
  rw [RingEquiv.symm_apply_eq, bottEquiv_inl]

/-- The inverse sends the pullback of the Bott class to `ε`. -/
@[simp] theorem bottEquiv_symm_pullback_snd_sphereBottClass :
    (bottEquiv X).symm (pullback ℂ .snd sphereBottClass) = ε := by
  rw [RingEquiv.symm_apply_eq, bottEquiv_eps]

/-- The rank of `a + b ε` under the periodicity isomorphism is that of `a`. -/
@[simp] theorem rankHom_bottEquiv (a : (TopologicalKZero ℂ X)[ε]) :
    rankHom ℂ (X × OnePoint ℂ) (bottEquiv X a) = (rankHom ℂ X a.fst).comap .fst := by
  rw [bottEquiv_apply, map_add, rankHom_mul, rankHom_pullback, rankHom_pullback, rankHom_pullback,
    rankHom_sphereBottClass]
  ext
  simp

/-- **Naturality of Bott periodicity.** The periodicity isomorphisms commute with pullback along a
map `h : X' → X`. -/
theorem pullback_bottEquiv {X' : Type v} [TopologicalSpace X'] [CompactSpace X'] [RegularSpace X']
    (h : C(X', X)) (a : (TopologicalKZero ℂ X)[ε]) :
    pullback ℂ (h.prodMap (.id (OnePoint ℂ))) (bottEquiv X a) =
      bottEquiv X' (.inl (pullback ℂ h a.fst) + .inr (pullback ℂ h a.snd)) := by
  have h₁ : ContinuousMap.fst.comp (h.prodMap (.id (OnePoint ℂ))) = h.comp .fst := rfl
  have h₂ : ContinuousMap.snd.comp (h.prodMap (.id (OnePoint ℂ))) = .snd := rfl
  simp [bottEquiv_apply, pullback_mul, pullback_pullback, h₁, h₂]

/-- **The inverse on the bundle clutched by a linear pencil.** The class of the bundle clutched by
`zᵏ (z a + b)` from `E` to `F` corresponds to `[E] + (k [E] + [V]) ε`, where `V` is the inner
spectral subbundle of the pencil. -/
theorem bottEquiv_symm_of_sphereClutchingFunctor_linearPencil {E F : FiniteRankAtlas ℂ X}
    (a b : E ⟶ F) [IsIso (linearPencilHom a b)]
    {φ : E.pullback (ContinuousMap.fst : C(X × Circle, X)) ≅ F.pullback .fst}
    (hφ : φ.hom = linearPencilHom a b) (k : ℤ) :
    (bottEquiv X).symm
        (SplitK0.of ((sphereClutchingFunctor ℂ X).obj ⟨E, F, φ ≪≫ circlePowIso _ k⟩)) =
      .inl (SplitK0.of E) + .inr (k • SplitK0.of E + SplitK0.of (linearPencilInner a b)) := by
  rw [RingEquiv.symm_apply_eq, of_sphereClutchingFunctor_linearPencil a b hφ]
  simp only [map_add, bottEquiv_inl, bottEquiv_inr, map_zsmul, mul_add, add_mul, mul_one,
    smul_mul_assoc, mul_smul_comm, add_assoc]

/-- **The inverse on the bundle clutched by a polynomial.** The class of the bundle clutched from
`E` by `zᵏ p(z)` corresponds to `[E] + (k [E] + [V]) ε`, where `V` is the inner bundle of `p`. -/
theorem bottEquiv_symm_of_sphereClutchingFunctor_polynomialEnd {E : FiniteRankAtlas ℂ X} {d : ℕ}
    {b : Bicone fun _ : Fin (d + 1) ↦ E} (hb : b.IsBilimit) {p : (End E)[X]}
    (hp : p.natDegree ≤ d) [IsIso (companionPencilHom hb p)]
    {φ : E.pullback (ContinuousMap.fst : C(X × Circle, X)) ≅ E.pullback .fst}
    (hφ : φ.hom = (polynomialEnd E p).asHom) (k : ℤ) :
    (bottEquiv X).symm
        (SplitK0.of ((sphereClutchingFunctor ℂ X).obj ⟨E, E, φ ≪≫ circlePowIso _ k⟩)) =
      .inl (SplitK0.of E) + .inr (k • SplitK0.of E + SplitK0.of (companionPencilInner hb p)) := by
  rw [RingEquiv.symm_apply_eq, of_sphereClutchingFunctor_polynomialEnd hb hp hφ]
  simp only [map_add, bottEquiv_inl, bottEquiv_inr, map_zsmul, mul_add, add_mul, mul_one,
    smul_mul_assoc, mul_smul_comm, add_assoc]

end Periodicity

end TopologicalKZero

end TauCeti
