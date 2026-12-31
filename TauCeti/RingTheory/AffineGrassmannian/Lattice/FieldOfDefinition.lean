/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Module.ProjectiveLattice.AwayNatCast
public import TauCeti.Algebra.Order.BigOperators.Dominance
public import TauCeti.RingTheory.AffineGrassmannian.Lattice.RelativePosition
public import TauCeti.RingTheory.WittVector.FractionRing
public import Mathlib.FieldTheory.IntermediateField.Basic
public import Mathlib.RingTheory.AlgebraicIndependent.TranscendenceBasis
import TauCeti.Algebra.Algebra.IsUnit
import TauCeti.FieldTheory.IntermediateField.Adjoin.AlgebraicIndependent
import TauCeti.LinearAlgebra.Matrix.Echelon.KernelBasis
import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.Block.Unipotent
import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.Map
import TauCeti.Order.Monotone.Basic
import TauCeti.RingTheory.WittVector.Frobenius.Basic
import TauCeti.RingTheory.WittVector.MapEquiv

/-!
# Fields of definition of chains of Witt vector lattices

Let `K` be a field of characteristic `p` and `M` a perfect extension field. Let `Λ₀, …, Λ_d` be a
chain of `W(M)`-lattices in `W(M)[1/p]ⁿ` such that the relative position of `Λ_j` and `Λ_{j+1}` is
at most `μ_j`, for antitone `μ_j : Fin n → ℤ`. Suppose that `Λ₀` and `Λ_d` come from lattices over
`W(K)` in relative position `l`. Then the whole chain comes from lattices over `W(E)`, for a perfect
intermediate field `E` with

`2 · trdeg_K E ≤ ⟨2ρ, ∑ j, μ_j - l⟩`

(`TauCeti.ProjectiveLattice.exists_intermediateField_forall_awayNatCastBaseChange_eq_of_chain`).
Here `⟨2ρ, ·⟩` is `TauCeti.twoRhoPairing`. This is the estimate on points behind the semismallness
of the convolution map of the Witt vector affine Grassmannian of `GL_n`.

## The proof

The chain is constructed from its end `Λ_d` backwards, one step at a time, and each step is refined
to steps whose bound has values in `{m, m + 1}` for some `m`. So let `Λ'` be a lattice over `W(E)`
in relative position `l` to `Λ₀`, for antitone `l`, and let `Λ` be a lattice over `W(M)` whose
position to `Λ'` has values in `{m, m + 1}`. Such lattices `Λ` correspond to subspaces of `Mⁿ`, and
the reduced echelon form of the subspace gives a set `P` of pivots and coordinates `c i j ∈ M` for
`i ∈ P`, `j ∉ P` and `i < j`. In terms of `Λ₀`, the lattice `Λ` is
`g · u · diag(p ^ (l - b)) W(M)ⁿ`, for a matrix `g` over `W(E)[1/p]`, the vector `b` with entries
`m` on `P` and `m + 1` outside `P`, and a unipotent matrix `u` with the entries
`p ^ (l i - l j) [c i j]`, which are integral because `l` is antitone. So `Λ` is defined over every
perfect field containing `E` and the `c i j`, and it has relative position `l - b` to `Λ₀`. The
number `N` of the pairs `(i, j)` satisfies `2 N = #P · #Pᶜ - ⟨2ρ, b⟩`, so the defect `2 N` is
exactly accounted for by the relative position to `Λ₀`.

## References

* X. Zhu, *Affine Grassmannians and the geometric Satake in mixed characteristic*, Ann. of Math.
  185 (2017), 403–492, §2.1.2 and §2.2–2.4.
* I. Mirković and K. Vilonen, *Geometric Langlands duality and representations of algebraic groups
  over commutative rings*, Ann. of Math. 166 (2007), §4, for the equal characteristic statement.
-/

public section

open Finset Matrix

namespace TauCeti.ProjectiveLattice

variable {p : ℕ} [Fact p.Prime] {n : ℕ}

local notation "𝕎" => WittVector p

/-! ### Minuscule steps -/

section Minuscule

/-- The block unipotent matrix with the entries `c i j` for `i ∈ P` and `j ∉ P`. -/
private def pivotGL {R : Type*} [CommRing R] (P : Finset (Fin n)) (c : Matrix (Fin n) (Fin n) R) :
    GL (Fin n) R :=
  (Equiv.sumCompl (· ∈ P)).reindexGL R (upperBlockGL (c.submatrix (↑) (↑)))

private theorem pivotGL_apply {R : Type*} [CommRing R] (P : Finset (Fin n))
    (c : Matrix (Fin n) (Fin n) R) (i j : Fin n) :
    pivotGL P c i j = if i ∈ P ∧ j ∉ P then c i j else (1 : Matrix (Fin n) (Fin n) R) i j := by
  unfold pivotGL
  -- The two sides use different, but equal, enumerations of the elements of `P`.
  convert! coe_reindexGL_sumCompl_upperBlockGL_apply (· ∈ P) (c.submatrix (↑) (↑)) i j

private theorem inv_pivotGL {R : Type*} [CommRing R] (P : Finset (Fin n))
    (c : Matrix (Fin n) (Fin n) R) : (pivotGL P c)⁻¹ = pivotGL P (-c) := by
  rw [pivotGL, pivotGL, ← map_inv, upperBlockGL_inv, submatrix_neg, Pi.neg_apply,
    Pi.neg_apply]

private theorem map_pivotGL {R S : Type*} [CommRing R] [CommRing S] (f : R →+* S)
    (P : Finset (Fin n)) (c : Matrix (Fin n) (Fin n) R) :
    GeneralLinearGroup.map f (pivotGL P c) = pivotGL P (c.map f) := by
  rw [pivotGL, pivotGL, GeneralLinearGroup.map_reindexGL, GeneralLinearGroup.map_upperBlockGL,
    submatrix_map]

/-- For antitone `l`, moving `diag(ξ ^ l)` past a block unipotent matrix multiplies the entry
`c i j` by `ξ ^ (l i - l j)`, which is integral. -/
private theorem diagonal_mul_map_pivotGL {B K : Type*} [CommRing B] [CommRing K] [Algebra B K]
    {ξ : B} (hξ : IsUnit (algebraMap B K ξ)) {l : Fin n → ℤ} (hl : Antitone l) (P : Finset (Fin n))
    {c : Matrix (Fin n) (Fin n) B} (hc : ∀ i j, c i j ≠ 0 → i < j) :
    GeneralLinearGroup.diagonal (fun i ↦ hξ.unit ^ l i) *
        GeneralLinearGroup.map (algebraMap B K) (pivotGL P c) =
      GeneralLinearGroup.map (algebraMap B K)
        (pivotGL P (of fun i j ↦ ξ ^ (l i - l j).toNat * c i j)) *
          GeneralLinearGroup.diagonal (fun i ↦ hξ.unit ^ l i) := by
  ext i j
  rw [GeneralLinearGroup.coe_mul, GeneralLinearGroup.coe_mul, GeneralLinearGroup.coe_diagonal_apply,
    diagonal_mul, mul_diagonal, GeneralLinearGroup.map_apply, GeneralLinearGroup.map_apply,
    pivotGL_apply, pivotGL_apply]
  split_ifs with h
  · by_cases h : c i j = 0
    · simp [h]
    · rw [IsUnit.val_unit_zpow_eq_mul_algebraMap_pow_of_le hξ (hl (hc i j h).le), of_apply, map_mul]
      ring
  · by_cases hij : i = j
    · simp [hij, mul_comm]
    · simp [Matrix.one_apply_ne hij]

variable {M : Type*} [Field M] [CharP M p] [PerfectRing M p]

omit [CharP M p] [PerfectRing M p] in
/-- Modulo `p`, the inverse of the block unipotent matrix of the Teichmüller lifts of the `c i j`
subtracts from the coordinate `i ∈ P` the combination of the other coordinates given by `c`. -/
private theorem constantCoeff_inv_pivotGL_mulVec {P : Finset (Fin n)} (c : Matrix (Fin n) (Fin n) M)
    (w : Fin n → 𝕎 M) {i : Fin n} (hi : i ∈ P) :
    WittVector.constantCoeff
        (((pivotGL P (c.map (WittVector.teichmuller p)))⁻¹.val *ᵥ w) i) =
      WittVector.constantCoeff (w i) -
        ∑ j with j ∉ P, c i j * WittVector.constantCoeff (w j) := by
  have h (j : Fin n) : WittVector.constantCoeff
      (pivotGL P (-c.map (WittVector.teichmuller p)) i j * w j) =
        (if i = j then WittVector.constantCoeff (w j) else 0) -
          if j ∉ P then c i j * WittVector.constantCoeff (w j) else 0 := by
    have ht (a : M) : WittVector.constantCoeff (WittVector.teichmuller p a) = a := by
      rw [WittVector.constantCoeff_apply, WittVector.teichmuller_coeff_zero]
    by_cases hj : j ∈ P
    · simp [pivotGL_apply, hj, Matrix.one_apply, apply_ite WittVector.constantCoeff]
    · have hij : i ≠ j := fun h ↦ hj (h ▸ hi)
      simp [pivotGL_apply, hi, hj, hij, ht, -WittVector.constantCoeff_apply]
  rw [inv_pivotGL, mulVec, dotProduct, map_sum, sum_congr rfl fun j _ ↦ h j, sum_sub_distrib,
    sum_ite_eq, ite_eq_left (mem_univ i), ← sum_filter]

/-- **The echelon form of a lattice between `p W(M)ⁿ` and `W(M)ⁿ`.** A translate of
`diag(p ^ 1_A) W(M)ⁿ` by `h ∈ GLₙ(W(M))` is the translate of some `diag(p ^ 1_P) W(M)ⁿ` by a block
unipotent matrix whose entries are Teichmüller lifts and lie above the diagonal. -/
private theorem exists_map_smul_diagonal_eq
    {hM : IsUnit (algebraMap (𝕎 M) (Localization.Away (p : 𝕎 M)) p)}
    (h : GL (Fin n) (𝕎 M)) (A : Finset (Fin n)) :
    ∃ (P : Finset (Fin n)) (c : Matrix (Fin n) (Fin n) M),
      (∀ i j, c i j ≠ 0 → i ∈ P ∧ j ∉ P ∧ i < j) ∧
      GeneralLinearGroup.map (algebraMap (𝕎 M) (Localization.Away (p : 𝕎 M))) h •
        diagonal (fun i ↦ if i ∈ A then 1 else 0) hM =
      GeneralLinearGroup.map (algebraMap (𝕎 M) (Localization.Away (p : 𝕎 M)))
        (pivotGL P (c.map (WittVector.teichmuller p))) •
          diagonal (fun i ↦ if i ∈ P then 1 else 0) hM := by
  classical
  -- An integral vector `w` lies in the lattice exactly when `H` kills its reduction.
  let H : Matrix (Fin n) (Fin n) M :=
    of fun i ↦ if i ∈ A then (↑h⁻¹ : Matrix _ _ (𝕎 M)).map WittVector.constantCoeff i else 0
  let P : Finset (Fin n) := {i | ¬IsFreeColumn (List.ofFn H) i}
  let c : Matrix (Fin n) (Fin n) M :=
    of fun i j ↦ if i ∈ P ∧ j ∉ P then kernelVector (List.ofFn H) j i else 0
  refine ⟨P, c, fun i j hij ↦ ?_, ?_⟩
  · obtain ⟨⟨hi, hj⟩, hij⟩ : (i ∈ P ∧ j ∉ P) ∧ kernelVector (List.ofFn H) j i ≠ 0 := by
      simpa only [c, of_apply, ne_eq, ite_eq_right_iff, Classical.not_imp] using hij
    exact ⟨hi, hj, lt_of_le_of_ne (not_lt.1 fun h ↦ hij (kernelVector_eq_zero_of_lt h))
      fun h ↦ hj (h ▸ hi)⟩
  have e (T : Finset (Fin n)) : (fun i ↦ if i ∈ T then (1 : ℤ) else 0) =
      fun i ↦ ((if i ∈ T then 1 else 0 : ℕ) : ℤ) := by simp
  have hp (x : 𝕎 M) : (p : 𝕎 M) ∣ x ↔ WittVector.constantCoeff x = 0 := by
    rw [← WittVector.coeff_zero_eq_zero_iff_p_dvd p (surjective_frobenius M p),
      WittVector.constantCoeff_apply]
  rw [e, e, map_smul_diagonal_natCast_eq_iff]
  intro w
  have hH : (∀ i, (p : 𝕎 M) ^ (if i ∈ A then 1 else 0) ∣ ((↑h⁻¹ : Matrix _ _ (𝕎 M)) *ᵥ w) i) ↔
      H *ᵥ (WittVector.constantCoeff ∘ w) = 0 := by
    rw [funext_iff]
    refine forall_congr' fun i ↦ ?_
    by_cases hi : i ∈ A
    · rw [ite_eq_left hi, pow_one, hp, RingHom.map_mulVec]
      simp [H, mulVec, hi]
    · simp [H, mulVec, hi]
  rw [hH, mulVec_eq_zero_iff_forall_not_isFreeColumn]
  refine forall_congr' fun i ↦ ?_
  by_cases hi : i ∈ P
  · have hi' : ¬IsFreeColumn (List.ofFn H) i := by simpa [P] using hi
    rw [ite_eq_left hi, pow_one, hp, constantCoeff_inv_pivotGL_mulVec c w hi, sub_eq_zero]
    simp only [hi', not_false_eq_true, forall_const, Function.comp_apply]
    refine Eq.congr rfl (sum_congr (by ext; simp [P]) fun j hj ↦ ?_)
    simp only [c, of_apply, hi, (mem_filter.1 hj).2, not_false_eq_true, and_self, ite_true]
  · simp [hi, show IsFreeColumn (List.ofFn H) i by simpa [P] using hi]

/-- **The normal form of a minuscule step.** Let `G diag(p ^ l) W(M)ⁿ` be a lattice, for antitone
`l`, and let `Λ` be a lattice whose relative position to it has values in `{m, m + 1}`. Let `P` be
the set of pivots and `b` the vector with entries `m` on `P` and `m + 1` outside `P`. Then `Λ` is
`G u diag(p ^ (l - b)) W(M)ⁿ` for a unipotent matrix `u` with entries `p ^ (l i - l j) [c i j]`. -/
private theorem exists_eq_smul_diagonal_of_hasRelativePosition
    {hM : IsUnit (algebraMap (𝕎 M) (Localization.Away (p : 𝕎 M)) p)}
    {G : GL (Fin n) (Localization.Away (p : 𝕎 M))} {l a : Fin n → ℤ} {m : ℤ} (hl : Antitone l)
    (ha : ∀ i, a i = m ∨ a i = m + 1)
    {Λ : ProjectiveLattice (𝕎 M) (Localization.Away (p : 𝕎 M))
      (Fin n → Localization.Away (p : 𝕎 M))}
    (hΛ : HasRelativePosition hM a Λ (G • diagonal l hM)) :
    ∃ (P : Finset (Fin n)) (c : Matrix (Fin n) (Fin n) M),
      (∀ i j, c i j ≠ 0 → i ∈ P ∧ j ∉ P ∧ i < j) ∧
      HasRelativePosition hM (fun i ↦ if i ∈ P then m else m + 1) Λ (G • diagonal l hM) ∧
      Λ = (G * GeneralLinearGroup.map (algebraMap (𝕎 M) (Localization.Away (p : 𝕎 M)))
        (pivotGL P (of fun i j ↦
          (p : 𝕎 M) ^ (l i - l j).toNat * WittVector.teichmuller p (c i j)))) •
          diagonal (fun i ↦ l i - if i ∈ P then m else m + 1) hM := by
  obtain ⟨x, rfl, hx⟩ := hasRelativePosition_iff.1 hΛ
  rw [← diagGL_smul_standard, ← diagGL_smul_standard, smul_smul, smul_smul,
    smul_standard_eq_smul_standard_iff] at hx
  obtain ⟨u, hu⟩ := hx
  obtain ⟨P, c, hc, hP⟩ := exists_map_smul_diagonal_eq (hM := hM) u⁻¹ {i | a i = m}
  let b (i : Fin n) : ℤ := if i ∈ P then m else m + 1
  have key : x • standard (𝕎 M) (Localization.Away (p : 𝕎 M)) (Fin n) =
      (G * GeneralLinearGroup.diagonal (fun i ↦ hM.unit ^ l i)) •
        GeneralLinearGroup.map (algebraMap (𝕎 M) (Localization.Away (p : 𝕎 M)))
          (pivotGL P (c.map (WittVector.teichmuller p))) • diagonal (-b) hM := by
    have hx : x = G * GeneralLinearGroup.diagonal (fun i ↦ hM.unit ^ l i) *
        GeneralLinearGroup.map (algebraMap (𝕎 M) (Localization.Away (p : 𝕎 M))) u⁻¹ *
          (GeneralLinearGroup.diagonal fun i ↦ hM.unit ^ a i)⁻¹ := by
      rw [map_inv, hu]
      group
    have hinv : (GeneralLinearGroup.diagonal fun i ↦ hM.unit ^ a i)⁻¹ =
        GeneralLinearGroup.diagonal fun i ↦ hM.unit ^ (-a) i := by
      simp [← map_inv, Pi.inv_def]
    have h₁ : -a = fun i ↦ -(m + 1) + if i ∈ ({i | a i = m} : Finset (Fin n)) then 1 else 0 := by
      ext i
      have := ha i
      simp only [Pi.neg_apply, mem_filter_univ]
      split_ifs <;> omega
    have h₂ : -b = fun i ↦ -(m + 1) + if i ∈ P then 1 else 0 := by
      ext i
      simp only [Pi.neg_apply, b]
      split_ifs <;> omega
    rw [hx, hinv, mul_smul, mul_smul, diagGL_smul_standard, h₁, h₂, smul_diagonal_const_add,
      smul_diagonal_const_add, hP]
  refine ⟨P, c, hc, ?_, ?_⟩
  · rw [key, ← diagGL_smul_standard l, smul_smul G, hasRelativePosition_smul_iff,
      ← map_smul_standard (pivotGL P (c.map (WittVector.teichmuller p))),
      hasRelativePosition_smul_iff, ← diagonal_zero hM]
    simpa using hasRelativePosition_diagonal_diagonal (hξ := hM) (-b) 0
  · rw [key, mul_smul, smul_smul (GeneralLinearGroup.diagonal _), diagonal_mul_map_pivotGL hM hl,
      mul_smul, diagGL_smul_diagonal, mul_smul]
    · simp only [Matrix.map_apply, Pi.add_def, Pi.neg_apply, sub_eq_add_neg, b]
    · intro i j h
      refine (hc i j fun h' ↦ h ?_).2.2
      rw [Matrix.map_apply, h', WittVector.teichmuller_zero]

end Minuscule

/-! ### Descent of the steps -/

section Descent

/-- **The field of definition of a minuscule step.** Let `Λ₀` and `Λ'` be lattices over a field `E`
of characteristic `p`, in relative position `l` for antitone `l`, and let `Λ` be a lattice over an
extension field `M` whose relative position to `Λ'` has values in `{m, m + 1}`. Then there is a set
`P` such that `Λ` has relative position `m` on `P` and `m + 1` outside `P` to `Λ'`, and `Λ` is
defined over all perfect fields containing `E` and certain elements of `M`, one for each pair
`i < j` with `i ∈ P` and `j ∉ P`. Its relative position to `Λ₀` is `l` minus the relative position
to `Λ'`. -/
private theorem exists_finset_of_hasRelativePosition {E M : Type*} [Field E] [CharP E p]
    [Field M] [CharP M p] [PerfectRing M p]
    {hE : IsUnit (algebraMap (𝕎 E) (Localization.Away (p : 𝕎 E)) p)}
    {hM : IsUnit (algebraMap (𝕎 M) (Localization.Away (p : 𝕎 M)) p)} {f : E →+* M}
    {Λ₀ Λ' : ProjectiveLattice (𝕎 E) (Localization.Away (p : 𝕎 E))
      (Fin n → Localization.Away (p : 𝕎 E))}
    {Λ : ProjectiveLattice (𝕎 M) (Localization.Away (p : 𝕎 M))
      (Fin n → Localization.Away (p : 𝕎 M))}
    {l a : Fin n → ℤ} {m : ℤ} (hl : Antitone l) (h : HasRelativePosition hE l Λ₀ Λ')
    (ha : ∀ i, a i = m ∨ a i = m + 1)
    (hΛ : HasRelativePosition hM a Λ (Λ'.awayNatCastBaseChange (WittVector.map f))) :
    ∃ (P : Finset (Fin n)) (s : Finset M),
      #s ≤ #{x : Fin n × Fin n | x.1 ∈ P ∧ x.2 ∉ P ∧ x.1 < x.2} ∧
      HasRelativePosition hM (fun i ↦ if i ∈ P then m else m + 1) Λ
        (Λ'.awayNatCastBaseChange (WittVector.map f)) ∧
      ∀ {F : Type*} [Field F] [CharP F p] [PerfectRing F p]
        {hF : IsUnit (algebraMap (𝕎 F) (Localization.Away (p : 𝕎 F)) p)} (i : E →+* F)
        (j : F →+* M), j.comp i = f → (∀ x ∈ s, x ∈ j.range) →
        ∃ Λ₁ : ProjectiveLattice (𝕎 F) (Localization.Away (p : 𝕎 F))
            (Fin n → Localization.Away (p : 𝕎 F)),
          Λ₁.awayNatCastBaseChange (WittVector.map j) = Λ ∧
          HasRelativePosition hF (fun i ↦ l i - if i ∈ P then m else m + 1)
            (Λ₀.awayNatCastBaseChange (WittVector.map i)) Λ₁ := by
  classical
  obtain ⟨g, rfl, rfl⟩ := hasRelativePosition_iff.1 h
  rw [awayNatCastBaseChange_GL_smul, awayNatCastBaseChange_diagonal _ _ hE hM] at hΛ ⊢
  obtain ⟨P, c, hc, hP, rfl⟩ := exists_eq_smul_diagonal_of_hasRelativePosition hl ha hΛ
  refine ⟨P, image (fun x ↦ c x.1 x.2) {x : Fin n × Fin n | x.1 ∈ P ∧ x.2 ∉ P ∧ x.1 < x.2},
    card_image_le, hP, fun {F} _ _ _ hF i j hij hs ↦ ?_⟩
  -- The coordinates `c x y` lie in `F`.
  have hc' (x y : Fin n) : ∃ d : F, j d = c x y := by
    by_cases h : c x y = 0
    · exact ⟨0, by rw [map_zero, h]⟩
    · exact hs _ (mem_image.2 ⟨(x, y), by simpa using hc x y h, rfl⟩)
  choose d hd using hc'
  let N : Matrix (Fin n) (Fin n) (𝕎 F) :=
    of fun x y ↦ (p : 𝕎 F) ^ (l x - l y).toNat * WittVector.teichmuller p (d x y)
  have hN : N.map (WittVector.map j) =
      of fun x y ↦ (p : 𝕎 M) ^ (l x - l y).toNat * WittVector.teichmuller p (c x y) := by
    ext x y
    simp only [N, Matrix.map_apply, of_apply, map_mul, map_pow, map_natCast,
      WittVector.map_teichmuller, hd]
  refine ⟨(GeneralLinearGroup.map (Localization.awayNatCastMap p (WittVector.map i)) g *
    GeneralLinearGroup.map (algebraMap (𝕎 F) (Localization.Away (p : 𝕎 F))) (pivotGL P N)) •
      diagonal (fun i ↦ l i - if i ∈ P then m else m + 1) hF, ?_, ?_⟩
  · have h₁ : GeneralLinearGroup.map (Localization.awayNatCastMap p (WittVector.map j))
        (GeneralLinearGroup.map (Localization.awayNatCastMap p (WittVector.map i)) g) =
          GeneralLinearGroup.map (Localization.awayNatCastMap p (WittVector.map f)) g := by
      rw [← GeneralLinearGroup.map_comp_apply, ← GeneralLinearGroup.map_comp,
        ← Localization.awayNatCastMap_comp, ← WittVector.map_comp, hij]
    have h₂ : GeneralLinearGroup.map (Localization.awayNatCastMap p (WittVector.map j))
        (GeneralLinearGroup.map (algebraMap (𝕎 F) (Localization.Away (p : 𝕎 F))) (pivotGL P N)) =
        GeneralLinearGroup.map (algebraMap (𝕎 M) (Localization.Away (p : 𝕎 M)))
          (pivotGL P (N.map (WittVector.map j))) := by
      rw [← map_pivotGL]
      ext x y
      simp
    rw [awayNatCastBaseChange_GL_smul, awayNatCastBaseChange_diagonal _ _ hF hM, map_mul, h₁, h₂,
      hN]
  · refine hasRelativePosition_iff.2 ⟨_, ?_, rfl⟩
    rw [mul_smul, map_smul_standard, awayNatCastBaseChange_GL_smul, awayNatCastBaseChange_standard]

/-- The pairing of `2ρ` with a vector `b` with values in `{m, m + 1}`, in terms of the set of
indices where the value is `m`. -/
private theorem twoRhoPairing_eq_of_forall_eq_or_eq {b : Fin n → ℤ} {m : ℤ} {P : Finset (Fin n)}
    (hb : ∀ i, b i = if i ∈ P then m else m + 1) : twoRhoPairing b =
      #P * #Pᶜ - 2 * #{x : Fin n × Fin n | x.1 ∈ P ∧ x.2 ∉ P ∧ x.1 < x.2} := by
  have h : b = (fun _ ↦ m + 1) - fun i ↦ if i ∈ P then 1 else 0 := by
    ext i
    rw [hb, Pi.sub_apply]
    split_ifs <;> omega
  rw [h, twoRhoPairing_sub, twoRhoPairing_const, twoRhoPairing_ite_mem, smul_eq_mul]
  ring

/-- If an antitone vector `μ` with values in `{m, m + 1}` has the same sum as the vector with
entries `m` on `P` and `m + 1` outside `P`, then it pairs with `2ρ` to `#P · #Pᶜ`. -/
private theorem twoRhoPairing_eq_card_mul_card_compl {μ : Fin n → ℤ} (hμ : Antitone μ) {m : ℤ}
    (hm : ∀ i, μ i = m ∨ μ i = m + 1) {P : Finset (Fin n)}
    (h : ∑ i, (if i ∈ P then m else m + 1) = ∑ i, μ i) : twoRhoPairing μ = #P * #Pᶜ := by
  let Q : Finset (Fin n) := {i | μ i = m}
  have hμ' (i) : μ i = if i ∈ Q then m else m + 1 := by
    have := hm i
    simp only [Q, mem_filter_univ]
    split_ifs <;> omega
  -- The value `m` is the smaller one, so it is not followed by `m + 1`.
  have hQ : #{x : Fin n × Fin n | x.1 ∈ Q ∧ x.2 ∉ Q ∧ x.1 < x.2} = 0 := by
    refine card_eq_zero.2 (filter_eq_empty_iff.2 fun x _ ⟨h, h', hlt⟩ ↦ h' ?_)
    have := hμ hlt.le
    have := hm x.2
    simp only [Q, mem_filter_univ] at h ⊢
    omega
  -- Both vectors take the value `m` equally often.
  have hPQ : #P = #Q := by
    have hsum (T : Finset (Fin n)) : ∑ i, (if i ∈ T then m else m + 1) = n * (m + 1) - #T := by
      rw [sum_congr rfl fun i _ ↦ (by split_ifs <;> simp :
        (if i ∈ T then m else m + 1) = m + 1 - if i ∈ T then 1 else 0)]
      simp
    rw [sum_congr rfl fun i _ ↦ hμ' i, hsum, hsum] at h
    omega
  rw [twoRhoPairing_eq_of_forall_eq_or_eq hμ', hQ, card_compl, card_compl, hPQ]
  simp

end Descent

/-! ### Chains -/

section Chain

variable {K M : Type*} [Field K] [Field M] [CharP M p] [PerfectRing M p] [Algebra K M]

/-- The lattice `Λ` over `W(M)` comes from a lattice in relative position `l` to `Λ₀` over every
perfect field between `K` and `M` which contains `s`. -/
private def IsDefinedOverAdjoin (s : Finset M) (l : Fin n → ℤ)
    (Λ₀ : ProjectiveLattice (𝕎 K) (Localization.Away (p : 𝕎 K))
      (Fin n → Localization.Away (p : 𝕎 K)))
    (Λ : ProjectiveLattice (𝕎 M) (Localization.Away (p : 𝕎 M))
      (Fin n → Localization.Away (p : 𝕎 M))) : Prop :=
  ∀ (E : IntermediateField K M) [CharP E p] [PerfectRing E p], (s : Set M) ⊆ E →
    ∃ Λ₁ : ProjectiveLattice (𝕎 E) (Localization.Away (p : 𝕎 E))
        (Fin n → Localization.Away (p : 𝕎 E)),
      Λ₁.awayNatCastBaseChange (WittVector.map (algebraMap E M)) = Λ ∧
      HasRelativePosition (IsLocalization.Away.algebraMap_isUnit (p : 𝕎 E)) l
        (Λ₀.awayNatCastBaseChange (WittVector.map (algebraMap K E))) Λ₁

/-- **A step with values in `{m, m + 1}`.** If the relative position of `Λ` and `Λ'` is at most `μ`
and `Λ'` is defined over the perfect fields containing `s`, then `Λ` is defined over the perfect
fields containing a larger set `s'`, and the growth of `s` is bounded by the change of the relative
position to `Λ₀`. -/
private theorem IsDefinedOverAdjoin.exists_of_hasRelativePositionLE_of_forall_eq_or_eq
    {Λ₀ : ProjectiveLattice (𝕎 K) (Localization.Away (p : 𝕎 K))
      (Fin n → Localization.Away (p : 𝕎 K))} {μ : Fin n → ℤ} (hμ : Antitone μ) {m : ℤ}
    (hm : ∀ i, μ i = m ∨ μ i = m + 1) {s : Finset M} {l : Fin n → ℤ}
    {Λ Λ' : ProjectiveLattice (𝕎 M) (Localization.Away (p : 𝕎 M))
      (Fin n → Localization.Away (p : 𝕎 M))}
    (hl : Antitone l) (hΛ' : IsDefinedOverAdjoin s l Λ₀ Λ')
    (h : HasRelativePositionLE (IsLocalization.Away.algebraMap_isUnit (p : 𝕎 M)) μ Λ Λ') :
    ∃ (s' : Finset M) (l' : Fin n → ℤ), s ⊆ s' ∧ Antitone l' ∧ IsDefinedOverAdjoin s' l' Λ₀ Λ ∧
      2 * (#s' : ℤ) + twoRhoPairing l ≤ 2 * #s + twoRhoPairing l' + twoRhoPairing μ := by
  classical
  obtain ⟨a, ha, haμ⟩ := hasRelativePositionLE_iff.1 h
  have ham (i) : a i = m ∨ a i = m + 1 := by
    have h₁ := haμ.apply_le (c := m + 1) (fun j ↦ by have := hm j; omega) i
    have h₂ := haμ.le_apply (c := m) (fun j ↦ by have := hm j; omega) i
    omega
  obtain ⟨C, hsC, hC, -, hCmin⟩ := exists_perfectRing_trdeg_eq_trdeg_adjoin (F := K) p (s : Set M)
  have : CharP C p := ((algebraMap C M).charP_iff_charP p).2 ‹_›
  obtain ⟨Λ₁, rfl, hΛ₁⟩ := hΛ' C hsC
  obtain ⟨P, t, ht, hP, hPΛ⟩ := exists_finset_of_hasRelativePosition hl hΛ₁ ham ha
  let b (i : Fin n) : ℤ := if i ∈ P then m else m + 1
  refine ⟨s ∪ t, (l - b) ∘ Tuple.sortDesc (l - b), subset_union_left, Tuple.antitone_sortDesc _,
    fun E _ _ hE ↦ ?_, ?_⟩
  · rw [coe_union, Set.union_subset_iff] at hE
    obtain ⟨Λ₂, h₁, h₂⟩ := hPΛ (hF := IsLocalization.Away.algebraMap_isUnit (p : 𝕎 E))
      (IntermediateField.inclusion (hCmin E ‹_› hE.1)).toRingHom (algebraMap E M) rfl
      fun x hx ↦ ⟨⟨x, hE.2 hx⟩, rfl⟩
    refine ⟨Λ₂, h₁, (hasRelativePosition_comp_perm_iff _).2 ?_⟩
    rwa [← awayNatCastBaseChange_comp, ← WittVector.map_comp, AlgHom.toRingHom_eq_coe,
      AlgHom.comp_algebraMap] at h₂
  · have h₁ := twoRhoPairing_eq_of_forall_eq_or_eq (b := b) fun _ ↦ rfl
    have h₂ := twoRhoPairing_eq_card_mul_card_compl hμ hm
      ((hP.hasRelativePositionLE_iff_majorizes (WittVector.irreducible p)).1 h).sum
    have h₃ := (Dominates.of_comp_perm (Tuple.antitone_sortDesc (l - b)) (.refl _)).twoRhoPairing_le
    have h₄ := card_union_le s t
    rw [twoRhoPairing_sub] at h₃
    zify at ht h₄
    linarith

/-- **One step of a chain.** If the relative position of `Λ` and `Λ'` is at most `μ` and `Λ'` is
defined over the perfect fields containing `s`, then `Λ` is defined over the perfect fields
containing a larger set `s'`, and the growth of `s` is bounded by the change of the relative
position to `Λ₀`. -/
private theorem IsDefinedOverAdjoin.exists_of_hasRelativePositionLE
    {Λ₀ : ProjectiveLattice (𝕎 K) (Localization.Away (p : 𝕎 K))
      (Fin n → Localization.Away (p : 𝕎 K))} {μ : Fin n → ℤ} (hμ : Antitone μ) :
    ∀ {s : Finset M} {l : Fin n → ℤ} {Λ Λ' : ProjectiveLattice (𝕎 M) (Localization.Away (p : 𝕎 M))
      (Fin n → Localization.Away (p : 𝕎 M))}, Antitone l → IsDefinedOverAdjoin s l Λ₀ Λ' →
    HasRelativePositionLE (IsLocalization.Away.algebraMap_isUnit (p : 𝕎 M)) μ Λ Λ' →
    ∃ (s' : Finset M) (l' : Fin n → ℤ), s ⊆ s' ∧ Antitone l' ∧ IsDefinedOverAdjoin s' l' Λ₀ Λ ∧
      2 * (#s' : ℤ) + twoRhoPairing l ≤ 2 * #s + twoRhoPairing l' + twoRhoPairing μ := by
  induction hμ using Antitone.induction_int with
  | step μ hμ hm =>
    obtain ⟨m, hm⟩ := hm
    exact fun hl hΛ' ↦ hΛ'.exists_of_hasRelativePositionLE_of_forall_eq_or_eq hμ hm hl
  | add μ μ' _ _ ih ih' =>
    intro s l Λ Λ' hl hΛ' h
    -- Refine the step to one with bound `μ` and one with bound `μ'`.
    obtain ⟨Γ, rfl, rfl, hΓ⟩ :=
      HasRelativePositionLE.exists_chain (μ := ![μ, μ']) (by simpa using h)
    obtain ⟨s₁, l₁, hs₁, hl₁, h₁, hle₁⟩ := ih' hl hΛ' (hΓ 1)
    obtain ⟨s₂, l₂, hs₂, hl₂, h₂, hle₂⟩ := ih hl₁ h₁ (hΓ 0)
    refine ⟨s₂, l₂, hs₁.trans hs₂, hl₂, h₂, ?_⟩
    rw [twoRhoPairing_add]
    linarith

variable [CharP K p]

/-- A chain whose last lattice comes from a lattice over `K` in relative position `l` to `Λ₀` is
defined over the perfect fields containing a finite set `s`, whose size is bounded in terms of the
bounds of the steps and the relative positions of the ends of the chain to `Λ₀`. -/
private theorem exists_forall_isDefinedOverAdjoin_of_chain
    {Λ₀ Λ' : ProjectiveLattice (𝕎 K) (Localization.Away (p : 𝕎 K))
      (Fin n → Localization.Away (p : 𝕎 K))} {d : ℕ} {μ : Fin d → Fin n → ℤ}
    (hμ : ∀ j, Antitone (μ j)) {l : Fin n → ℤ}
    (hl : HasRelativePosition (IsLocalization.Away.algebraMap_isUnit (p : 𝕎 K)) l Λ₀ Λ')
    {Λ : Fin (d + 1) → ProjectiveLattice (𝕎 M) (Localization.Away (p : 𝕎 M))
      (Fin n → Localization.Away (p : 𝕎 M))}
    (h : ∀ j, HasRelativePositionLE (IsLocalization.Away.algebraMap_isUnit (p : 𝕎 M)) (μ j)
      (Λ j.castSucc) (Λ j.succ))
    (hΛ : Λ (Fin.last d) = Λ'.awayNatCastBaseChange (WittVector.map (algebraMap K M))) :
    ∃ (s : Finset M) (l' : Fin (d + 1) → Fin n → ℤ), Antitone (l' 0) ∧
      (∀ j, IsDefinedOverAdjoin s (l' j) Λ₀ (Λ j)) ∧
      2 * (#s : ℤ) + twoRhoPairing l ≤ twoRhoPairing (l' 0) + ∑ j, twoRhoPairing (μ j) := by
  induction d with
  | zero =>
    refine ⟨∅, fun _ ↦ l ∘ Tuple.sortDesc l, Tuple.antitone_sortDesc l, fun j E _ _ _ ↦ ?_, by
      simpa using (Dominates.of_comp_perm (Tuple.antitone_sortDesc l) (.refl _)).twoRhoPairing_le⟩
    refine ⟨Λ'.awayNatCastBaseChange (WittVector.map (algebraMap K E)), ?_,
      (hasRelativePosition_comp_perm_iff _).2 (hl.awayNatCastBaseChange _ _)⟩
    rw [← awayNatCastBaseChange_comp, ← WittVector.map_comp, ← IsScalarTower.algebraMap_eq,
      show j = Fin.last 0 from Fin.ext (by omega), hΛ]
  | succ d ih =>
    obtain ⟨s, l', hl', hs, hle⟩ := ih (μ := fun j ↦ μ j.succ) (fun j ↦ hμ _)
      (Λ := fun j ↦ Λ j.succ) (fun j ↦ h j.succ) hΛ
    obtain ⟨s', l₀, hss', hl₀, hs', hle'⟩ :=
      (hs 0).exists_of_hasRelativePositionLE (hμ 0) hl' (h 0)
    refine ⟨s', Fin.cons l₀ l', by rwa [Fin.cons_zero],
      Fin.cases hs' fun j E _ _ hE ↦ hs j E ((coe_subset.2 hss').trans hE), ?_⟩
    rw [Fin.sum_univ_succ, Fin.cons_zero]
    linarith

/-- **The field of definition of a chain of lattices.** Let `K` be a field of characteristic `p`,
`M` a perfect extension field, and `Λ₀, …, Λ_d` a chain of `W(M)`-lattices such that the relative
position of `Λ_j` and `Λ_{j+1}` is at most `μ_j`, for antitone `μ_j`. Suppose that the ends of the
chain come from lattices over `W(K)` in relative position `l`. Then the whole chain comes from
lattices over `W(E)`, for a perfect intermediate field `E` with `2 trdeg_K E ≤ ⟨2ρ, ∑ j, μ_j - l⟩`.
-/
theorem exists_intermediateField_forall_awayNatCastBaseChange_eq_of_chain
    {Λ₀ Λ' : ProjectiveLattice (𝕎 K) (Localization.Away (p : 𝕎 K))
      (Fin n → Localization.Away (p : 𝕎 K))} {d : ℕ} {μ : Fin d → Fin n → ℤ}
    (hμ : ∀ j, Antitone (μ j)) {l : Fin n → ℤ}
    (hl : HasRelativePosition (IsLocalization.Away.algebraMap_isUnit (p : 𝕎 K)) l Λ₀ Λ')
    {Λ : Fin (d + 1) → ProjectiveLattice (𝕎 M) (Localization.Away (p : 𝕎 M))
      (Fin n → Localization.Away (p : 𝕎 M))}
    (h : ∀ j, HasRelativePositionLE (IsLocalization.Away.algebraMap_isUnit (p : 𝕎 M)) (μ j)
      (Λ j.castSucc) (Λ j.succ))
    (hΛ₀ : Λ 0 = Λ₀.awayNatCastBaseChange (WittVector.map (algebraMap K M)))
    (hΛ : Λ (Fin.last d) = Λ'.awayNatCastBaseChange (WittVector.map (algebraMap K M))) :
    ∃ E : IntermediateField K M, PerfectRing E p ∧
      (∃ r : ℕ, Algebra.trdeg K E ≤ r ∧ 2 * (r : ℤ) ≤ twoRhoPairing (∑ j, μ j - l)) ∧
      ∀ j, ∃ Λ₁ : ProjectiveLattice (𝕎 E) (Localization.Away (p : 𝕎 E))
          (Fin n → Localization.Away (p : 𝕎 E)),
        Λ₁.awayNatCastBaseChange (WittVector.map (algebraMap E M)) = Λ j := by
  obtain ⟨s, l', -, hs, hle⟩ := exists_forall_isDefinedOverAdjoin_of_chain hμ hl h hΛ
  obtain ⟨E, hsE, hE, htr, -⟩ := exists_perfectRing_trdeg_eq_trdeg_adjoin (F := K) p (s : Set M)
  have : CharP E p := ((algebraMap E M).charP_iff_charP p).2 ‹_›
  refine ⟨E, hE, ⟨#s, htr.trans_le (by simpa using trdeg_adjoin_le (F := K) (s : Set M)), ?_⟩,
    fun j ↦ (hs j E hsE).imp fun _ h ↦ h.1⟩
  -- The first lattice is `Λ₀`, so its relative position to `Λ₀` is zero.
  obtain ⟨Λ₁, h₁, h₂⟩ := hs 0 E hsE
  have h₃ := h₂.awayNatCastBaseChange (WittVector.map (algebraMap E M))
    (IsLocalization.Away.algebraMap_isUnit (p : 𝕎 M))
  rw [← awayNatCastBaseChange_comp, ← WittVector.map_comp, ← IsScalarTower.algebraMap_eq, h₁,
    hΛ₀] at h₃
  obtain ⟨σ, hσ⟩ := h₃.exists_perm ((hasRelativePosition_zero_iff (.powers (p : 𝕎 M))).2 rfl)
    (WittVector.irreducible p)
  rw [Pi.zero_comp] at hσ
  rw [hσ, twoRhoPairing_zero] at hle
  rw [twoRhoPairing_sub, twoRhoPairing_sum]
  linarith

end Chain

end TauCeti.ProjectiveLattice
