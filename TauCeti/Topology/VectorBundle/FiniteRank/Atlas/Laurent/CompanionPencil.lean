/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LinearAlgebra.Matrix.Companion.Pencil
public import TauCeti.Topology.VectorBundle.FiniteRank.Atlas.Laurent.LinearPencil
public import TauCeti.Topology.VectorBundle.FiniteRank.Atlas.Laurent.Polynomial

/-!
# The companion pencil of a polynomial clutching function

Let `E` be a complex bundle over a space `X` and `p = ∑ₖ pₖ Tᵏ` a polynomial of degree at most `d`
whose coefficients are endomorphisms of `E`. Its value `p(z)` at the coordinate `z` of the circle is
an endomorphism of the pullback of `E` to `X × S¹` (`TauCeti.FiniteRankAtlas.polynomialEnd`). This
file replaces it by an endomorphism that is linear in `z`, at the cost of adding `d` copies of `E`.

The *companion pencil* of `p` is the endomorphism of the pullback of `E^(d + 1)` with matrix
```
|  1   -z              |
|       1   -z         |
|            ⋱    ⋱    |
|                 1  -z|
| p_d   …        p₁  p₀|
```
(`TauCeti.FiniteRankAtlas.companionPencilHom`). It is the linear pencil `z (-N) + B`
(`TauCeti.FiniteRankAtlas.linearPencilHom`) with coefficients `-N` and `B` over `X`. Here `N` has
ones on the superdiagonal, and `B` has ones on the diagonal and last row `(p_d, …, p₀)`. The matrix
is `TauCeti.companionPencil` over the ring `End E`.

## Main results

* The pencil is invertible exactly when `p(z)` is
  (`TauCeti.FiniteRankAtlas.isIso_companionPencilHom_iff`).
* If `p(z)` is invertible, the pencil is homotopic through automorphisms to `diag(1, …, 1, p(z))`
  (`TauCeti.FiniteRankAtlas.exists_companionPencilHom_finiteRankAtlasHomotopic`). Row and column
  operations turn one into the other, and a unipotent matrix is homotopic to the identity along a
  straight line.
* The pencil is natural in the pair `(E, p)`
  (`TauCeti.FiniteRankAtlas.companionPencilHom_comp_pullbackMap`), and so compatible with direct
  sums. It commutes with pullback in `X`
  (`TauCeti.FiniteRankAtlas.pullbackMap_companionPencilHom`).

The biproduct `E^(d + 1)` may be any bilimit bicone. The bundles clutched by the pencil are compared
in `TauCeti/Topology/VectorBundle/FiniteRank/Atlas/Clutching/CompanionPencil.lean`.

## References

* M. F. Atiyah and R. Bott, *On the periodicity theorem for complex vector bundles*, Acta Math.
  112 (1964), 229–247.
* A. Hatcher, *Vector Bundles and K-Theory*, §2.1.
-/

public section

open Bundle CategoryTheory CategoryTheory.Limits Polynomial

namespace TauCeti.FiniteRankAtlas

universe u w

variable {X : Type u} [TopologicalSpace X] {E E' : FiniteRankAtlas ℂ X} {d : ℕ}
  {b : Bicone fun _ : Fin (d + 1) ↦ E} {b' : Bicone fun _ : Fin (d + 1) ↦ E'}

omit b b' in
/-- The value at `z` of a polynomial of degree at most one is a linear pencil. -/
theorem asHom_polynomialEnd_C_add_X_mul_C (f g : End E) :
    (polynomialEnd E (C g + Polynomial.X * C f)).asHom = linearPencilHom f.asHom g.asHom := by
  have h := asHom_polynomialEnd_X_pow_mul 1 (C f : (End E)[X])
  rw [pow_one, Nat.cast_one] at h
  rw [map_add, End.add_asHom, h, asHom_polynomialEnd_C, asHom_polynomialEnd_C, linearPencilHom_def,
    add_comm]

/-- **The companion pencil of a polynomial clutching function.** For a polynomial `p` with
coefficients endomorphisms of `E` and a biproduct `b.pt` of `d + 1` copies of `E`, this is the
endomorphism of the pullback of `b.pt` to `X × S¹` whose matrix has rows `(1, -z)` along the
diagonal and superdiagonal and last row `(p_d, …, p₀)`. It is defined as a linear pencil in `z`.
Its matrix is `companionPencilHom_eq_endRingEquivMatrix_symm`. -/
noncomputable def companionPencilHom (hb : b.IsBilimit) (p : (End E)[X]) :
    b.pt.pullback (ContinuousMap.fst : C(X × Circle, X)) ⟶ b.pt.pullback ContinuousMap.fst :=
  linearPencilHom (-(hb.endRingEquivMatrix.symm (superdiagonalShift (d + 1))).asHom)
    (hb.endRingEquivMatrix.symm (companionPencil d p 0)).asHom

/-- The companion pencil is the linear pencil `z (-N) + B`, where `B` has ones on the diagonal and
last row `(p_d, …, p₀)`, and `N` has ones on the superdiagonal. -/
theorem companionPencilHom_eq_linearPencilHom (hb : b.IsBilimit) (p : (End E)[X]) :
    companionPencilHom hb p =
      linearPencilHom (-(hb.endRingEquivMatrix.symm (superdiagonalShift (d + 1))).asHom)
        (hb.endRingEquivMatrix.symm (companionPencil d p 0)).asHom := (rfl)

/-- An invertible companion pencil is invertible when written as a linear pencil. -/
instance isIso_linearPencilHom_companionPencil (hb : b.IsBilimit) (p : (End E)[X])
    [IsIso (companionPencilHom hb p)] :
    IsIso (linearPencilHom (-(hb.endRingEquivMatrix.symm (superdiagonalShift (d + 1))).asHom)
      (hb.endRingEquivMatrix.symm (companionPencil d p 0)).asHom) := by
  rwa [← companionPencilHom_eq_linearPencilHom]

/-- The companion pencil is `B - z N`, where `B` has ones on the diagonal and last row
`(p_d, …, p₀)`, and `N` has ones on the superdiagonal. -/
theorem companionPencilHom_eq (hb : b.IsBilimit) (p : (End E)[X]) :
    companionPencilHom hb p =
      pullbackMap .fst (hb.endRingEquivMatrix.symm (companionPencil d p 0)).asHom -
        circlePow X 1 •
          pullbackMap .fst (hb.endRingEquivMatrix.symm (superdiagonalShift (d + 1))).asHom := by
  rw [companionPencilHom_eq_linearPencilHom, linearPencilHom_def, pullbackMap_neg, smul_neg,
    neg_add_eq_sub]

variable (hb : b.IsBilimit) (hb' : b'.IsBilimit)

/-- The constant coefficient of the companion pencil commutes with pullback. -/
private theorem pullbackMap_endRingEquivMatrix_symm_companionPencil {Y : Type w}
    [TopologicalSpace Y] (f : C(Y, X)) (p : (End E)[X]) :
    pullbackMap f (hb.endRingEquivMatrix.symm (companionPencil d p 0)).asHom =
      ((pullbackBiconeIsBilimit f hb).endRingEquivMatrix.symm
        (companionPencil d (p.map (pullbackEnd E f)) 0)).asHom := by
  rw [pullbackMap_endRingEquivMatrix_symm, companionPencil_map, map_zero]

/-- The linear coefficient of the companion pencil commutes with pullback. -/
private theorem pullbackMap_endRingEquivMatrix_symm_superdiagonalShift {Y : Type w}
    [TopologicalSpace Y] (f : C(Y, X)) :
    pullbackMap f (hb.endRingEquivMatrix.symm (superdiagonalShift (d + 1))).asHom =
      ((pullbackBiconeIsBilimit f hb).endRingEquivMatrix.symm
        (superdiagonalShift (d + 1))).asHom := by
  rw [pullbackMap_endRingEquivMatrix_symm, superdiagonalShift_map _ (map_zero _) (map_one _)]

/-- The matrix of the companion pencil is the matrix `TauCeti.companionPencil` over the
endomorphisms of the pullback of `E`, for the pullbacks of the coefficients of `p` and the scalar
`z`. -/
theorem companionPencilHom_eq_endRingEquivMatrix_symm (p : (End E)[X]) :
    companionPencilHom hb p =
      ((pullbackBiconeIsBilimit .fst hb).endRingEquivMatrix.symm
        (companionPencil d (p.map (pullbackEnd E .fst)) (.of (circlePow X 1 • 𝟙 _)))).asHom := by
  let P := E.pullback (ContinuousMap.fst : C(X × Circle, X))
  have h (M : Matrix (Fin (d + 1)) (Fin (d + 1)) (End P)) :
      End.of (circlePow X 1 • 𝟙 P) • M = circlePow X 1 • M := by
    ext i j
    simp
  let hP := pullbackBiconeIsBilimit (ContinuousMap.fst : C(X × Circle, X)) hb
  have hsmul (M : Matrix (Fin (d + 1)) (Fin (d + 1)) (End P)) :
      hP.endRingEquivMatrix.symm (circlePow X 1 • M) =
        circlePow X 1 • hP.endRingEquivMatrix.symm M := by
    have := map_smul (hP.endAlgEquivMatrix C(X × Circle, ℂ)).symm (circlePow X 1) M
    rwa [hP.endAlgEquivMatrix_symm_apply C(X × Circle, ℂ),
      hP.endAlgEquivMatrix_symm_apply C(X × Circle, ℂ)] at this
  rw [companionPencil_eq_sub_smul, h, map_sub, hsmul, End.sub_asHom, End.smul_asHom,
    companionPencilHom_eq, pullbackMap_endRingEquivMatrix_symm_companionPencil,
    pullbackMap_endRingEquivMatrix_symm_superdiagonalShift]

/-- **Invertibility of the companion pencil.** If `p` has degree at most `d`, its companion pencil
with `d + 1` blocks is invertible exactly when `p(z)` is. -/
theorem isIso_companionPencilHom_iff {p : (End E)[X]} (hp : p.natDegree ≤ d) :
    IsIso (companionPencilHom hb p) ↔ IsIso (polynomialEnd E p).asHom := by
  rw [companionPencilHom_eq_endRingEquivMatrix_symm, ← isUnit_iff_isIso, ← isUnit_iff_isIso,
    isUnit_map_iff, isUnit_companionPencil_iff (natDegree_map_le.trans hp), polynomialEnd_eq_eval]

/-- If `p` has degree at most `d` and its companion pencil with `d + 1` blocks is invertible, so is
that of `Xᵐ p` with `n + 1` blocks, for `m + d ≤ n`. -/
theorem isIso_companionPencilHom_X_pow_mul {m n : ℕ} {c : Bicone fun _ : Fin (n + 1) ↦ E}
    (hc : c.IsBilimit) {p : (End E)[X]} (hp : p.natDegree ≤ d) (hn : m + d ≤ n)
    [hb' : IsIso (companionPencilHom hb p)] :
    IsIso (companionPencilHom hc (Polynomial.X ^ m * p)) :=
  (isIso_companionPencilHom_iff hc
    ((natDegree_mul_le_of_le (natDegree_X_pow_le m) hp).trans hn)).2
      (isIso_asHom_polynomialEnd_X_pow_mul m ((isIso_companionPencilHom_iff hb hp).1 hb'))

/-- **Linearization of polynomial clutching functions.** If `p` has degree at most `d` and `p(z)` is
an automorphism `φ`, then its companion pencil with `d + 1` blocks is an automorphism, and it is
homotopic through automorphisms to `diag(1, …, 1, φ)`. -/
theorem exists_companionPencilHom_finiteRankAtlasHomotopic {p : (End E)[X]}
    (hp : p.natDegree ≤ d)
    {φ : E.pullback (ContinuousMap.fst : C(X × Circle, X)) ≅ E.pullback ContinuousMap.fst}
    (hφ : φ.hom = (polynomialEnd E p).asHom) :
    ∃ ψ : b.pt.pullback (ContinuousMap.fst : C(X × Circle, X)) ≅ b.pt.pullback ContinuousMap.fst,
      ψ.hom = companionPencilHom hb p ∧
        ((pullbackBiconeIsBilimit .fst hb).mapIso (pullbackBiconeIsBilimit .fst hb)
          (Fin.snoc (α := fun _ ↦ E.pullback .fst ≅ E.pullback .fst) (fun _ ↦ .refl _) φ)
            ).FiniteRankAtlasHomotopic ψ := by
  let hP := pullbackBiconeIsBilimit (ContinuousMap.fst : C(X × Circle, X)) hb
  let D := hP.mapIso hP
    (Fin.snoc (α := fun _ ↦ E.pullback .fst ≅ E.pullback .fst) (fun _ ↦ .refl _) φ)
  let q := p.map (pullbackEnd E (ContinuousMap.fst : C(X × Circle, X)))
  let z := End.of (circlePow X 1 • 𝟙 (E.pullback (ContinuousMap.fst : C(X × Circle, X))))
  -- The pencil is `L D U` with `L` and `U` unipotent.
  obtain ⟨L, hL, hL'⟩ := Iso.FiniteRankAtlasHomotopic.exists_refl_of_isNilpotent_matrix_sub_one hP
    (isNilpotent_lastRowTransvection_sub_one fun k : Fin d ↦ (divX^[d - k] q).eval z)
  obtain ⟨U, hU, hU'⟩ := Iso.FiniteRankAtlasHomotopic.exists_refl_of_isNilpotent_matrix_sub_one hP
    (isUpperUnitriangular_one_sub_smul_superdiagonalShift (d + 1) z).isNilpotent_sub_one
  have hD : D.hom = (hP.endRingEquivMatrix.symm
      (.diagonal (Fin.snoc (α := fun _ ↦ End _) 1 (q.eval z)))).asHom := by
    rw [hP.mapIso_hom_eq_endRingEquivMatrix_symm_diagonal]
    congr! 4 with i
    induction i using Fin.lastCases with
    | last => simp [hφ, polynomialEnd_eq_eval, q, z]
    | cast i => simp [End.ext_iff]
  refine ⟨U ≪≫ D ≪≫ L, ?_,
    by simpa using hU'.hcomp ((Iso.FiniteRankAtlasHomotopic.refl D).hcomp hL')⟩
  rw [companionPencilHom_eq_endRingEquivMatrix_symm,
    companionPencil_eq_mul (natDegree_map_le.trans hp), map_mul, map_mul, End.mul_asHom,
    End.mul_asHom, ← hL, ← hU, ← hD, Iso.trans_hom, Iso.trans_hom]

/-- **Naturality of the companion pencil.** Let `g : E ⟶ E'` intertwine the coefficients of `p` and
`p'`. Then the sum `G` of `d + 1` copies of `g` intertwines the two companion pencils. For the
inclusions and projections of a direct sum, this is additivity of the pencil. -/
theorem companionPencilHom_comp_pullbackMap {g : E ⟶ E'} {G : b.pt ⟶ b'.pt}
    (hG : ∀ i, b.ι i ≫ G = g ≫ b'.ι i) {p : (End E)[X]} {p' : (End E')[X]}
    (hp : ∀ k, (p.coeff k).asHom ≫ g = g ≫ (p'.coeff k).asHom) :
    companionPencilHom hb p ≫ pullbackMap .fst G =
      pullbackMap .fst G ≫ companionPencilHom hb' p' := by
  have h₀ := hb.endRingEquivMatrix_symm_asHom_comp hb' hG (A := companionPencil d p 0)
    (A' := companionPencil d p' 0) fun i j ↦ by
      induction i using Fin.lastCases with
      | last => simpa using hp _
      | cast i => obtain rfl | h := eq_or_ne i.castSucc j <;> simp [*]
  have h₁ := hb.endRingEquivMatrix_symm_asHom_comp hb' hG (A := superdiagonalShift (d + 1))
    (A' := superdiagonalShift (d + 1)) fun i j ↦ by
      by_cases h : (j : ℕ) = i + 1 <;> simp [superdiagonalShift_apply, h]
  rw [companionPencilHom_eq_linearPencilHom, companionPencilHom_eq_linearPencilHom]
  exact linearPencilHom_comp_pullbackMap_of_comp_eq
    (by rw [Preadditive.neg_comp, Preadditive.comp_neg, h₁]) h₀

/-- **The companion pencil commutes with base change.** The pullback along `h : X' → X` of the
companion pencil of `p` is the companion pencil of the polynomial with pulled-back coefficients. -/
@[simp] theorem pullbackMap_companionPencilHom {X' : Type w} [TopologicalSpace X'] (h : C(X', X))
    (p : (End E)[X]) :
    pullbackMap (h.prodMap (.id Circle)) (companionPencilHom hb p) =
      companionPencilHom (pullbackBiconeIsBilimit h hb) (p.map (pullbackEnd E h)) := by
  rw [companionPencilHom_eq_linearPencilHom, companionPencilHom_eq_linearPencilHom,
    ← pullbackMap_endRingEquivMatrix_symm_companionPencil,
    ← pullbackMap_endRingEquivMatrix_symm_superdiagonalShift, ← pullbackMap_neg]
  -- Both sides are maps between the pullbacks of `b.pt` along `(x', z) ↦ h x'`, which agree
  -- literally by `pullback_comp`, so the lemma is applied by unification.
  exact pullbackMap_linearPencilHom h _ _

end TauCeti.FiniteRankAtlas
