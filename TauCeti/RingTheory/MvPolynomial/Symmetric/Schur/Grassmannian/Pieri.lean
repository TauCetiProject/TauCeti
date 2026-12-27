/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Polynomial.Chern
public import TauCeti.Combinatorics.Young.Rect.Partitions
public import TauCeti.RingTheory.MvPolynomial.Symmetric.Elementary
public import TauCeti.RingTheory.MvPolynomial.Symmetric.Schur.Grassmannian.Basic
import TauCeti.Algebra.Algebra.Subalgebra.Lattice
import TauCeti.Algebra.Algebra.Subalgebra.LinearMap
import TauCeti.RingTheory.MvPolynomial.Symmetric.Complete.AlgHom
import TauCeti.RingTheory.MvPolynomial.Symmetric.FundamentalTheorem
import TauCeti.RingTheory.MvPolynomial.Symmetric.Schur.DualJacobiTrudi

/-!
# The Pieri rule determines the Grassmannian Schur quotient

Let `Λₙ ⧸ (h_{m+1}, …, h_{m+n})` be the quotient of the symmetric polynomials in `n` variables
studied in `TauCeti.RingTheory.MvPolynomial.Symmetric.Schur.Grassmannian.Basic`, with its basis of
Schur classes `s_μ` indexed by the diagrams `μ` in the `n × m` rectangle. This file proves the
Pieri rules in the quotient, where the strips leaving the rectangle are dropped, and shows that
either of them determines the quotient as a ring.

Consider a family `σ_μ` of elements of an `R`-algebra `A`, indexed by the diagrams in the
rectangle, with `σ_∅ = 1`, and special elements `c₁, …, c_m` such that

`c_r · σ_μ = ∑_ν σ_ν`,

the sum running over the `ν` in the rectangle for which `ν / μ` is a horizontal strip with `r`
cells. Then `s_μ ↦ σ_μ` is a homomorphism of `R`-algebras
(`TauCeti.IsGrassmannianRowPieri.algHom`), so that every relation of the quotient holds in `A`. In
particular the `σ_μ` satisfy Giambelli's formula

`σ_μ = det (c_{μᵢ - i + j})`, with `c₀ = 1` and `c_k = 0` for `k < 0` and `k > m`,

and `A` is isomorphic to the quotient if the `σ_μ` are a basis. The same holds for vertical strips,
special elements `d₁, …, dₙ`, and the determinants `det (d_{μ'ᵢ - i + j})` along the columns.

This is the algebraic half of the computation of the cohomology ring of the Grassmannian of
`n`-planes in `ℂ^{n+m}`. There `σ_μ` are the Schubert classes, `c_r = c_r(Q)` are the Chern classes
of the tautological quotient bundle and `d_r = c_r(S*)` those of the dual of the tautological
subbundle. Geometry has to provide the basis of Schubert classes and one Pieri rule; Giambelli's
formula and the presentation of the ring are then consequences. No geometry is used here.

## Main definitions

* `TauCeti.IsGrassmannianRowPieri`, `TauCeti.IsGrassmannianColumnPieri`: a family indexed by the
  diagrams in a rectangle satisfies the Pieri rule for horizontal, respectively vertical, strips.
* `TauCeti.IsGrassmannianRowPieri.algHom`, `TauCeti.IsGrassmannianColumnPieri.algHom`: the
  homomorphism `s_μ ↦ σ_μ` out of the quotient.
* `TauCeti.IsGrassmannianRowPieri.algEquiv`, `TauCeti.IsGrassmannianColumnPieri.algEquiv`: this
  homomorphism as an isomorphism, when the `σ_μ` are a basis.

## Main results

* `TauCeti.isGrassmannianRowPieri_grassmannianSchurBasis`,
  `TauCeti.isGrassmannianColumnPieri_grassmannianSchurBasis`: the Pieri rules in the quotient.
* `TauCeti.IsGrassmannianRowPieri.eq_det`, `TauCeti.IsGrassmannianColumnPieri.eq_det`:
  Giambelli's formula and its dual follow from the Pieri rule.
* `TauCeti.IsGrassmannianRowPieri.isGrassmannianColumnPieri`,
  `TauCeti.IsGrassmannianColumnPieri.isGrassmannianRowPieri`: each Pieri rule implies the other.

## References

* W. Fulton, *Young Tableaux*, Cambridge University Press, 1997, §9.4 (the deduction of
  Giambelli's formula and of the presentation from the basis theorem and Pieri's formula).
* [I. G. Macdonald, *Symmetric Functions and Hall Polynomials*][macdonald1995], Chapter I,
  (3.4), (3.5) (the Jacobi–Trudi identities), (5.16) and (5.17) (the Pieri rules).
-/

public section

noncomputable section

open MvPolynomial Finset

namespace TauCeti

variable {n m : ℕ}

/-! ### Families satisfying a Pieri rule in a rectangle -/

section Defs

variable {A : Type*} [Semiring A]

open scoped Classical in
/-- A family `σ` indexed by the Young diagrams in the `n × m` rectangle satisfies the **Pieri rule
for horizontal strips** with special elements `c₁, …, c_m` (indexed from `0`, so that `c j` is
`c_{j+1}`) if `σ_∅ = 1` and `c_r · σ_μ` is the sum of the `σ_ν` over the diagrams `ν` in the
rectangle for which `ν / μ` is a horizontal strip with `r` cells.

The Schubert classes of the Grassmannian of `n`-planes in `ℂ^{n+m}` are the model, with `c_r` the
Chern classes of the tautological quotient bundle. -/
structure IsGrassmannianRowPieri (σ : Set.Iic (YoungDiagram.rect n m) → A) (c : Fin m → A) :
    Prop where
  /-- The class of the empty diagram is the unit. -/
  apply_bot : σ ⊥ = 1
  /-- Multiplication by a special element adds the horizontal strips inside the rectangle. -/
  mul_apply (j : Fin m) (μ : Set.Iic (YoungDiagram.rect n m)) :
    c j * σ μ = ∑ ν : Set.Iic (YoungDiagram.rect n m) with
      ν.val.InterlacedBy μ.val ∧ ν.val.card = μ.val.card + (j + 1), σ ν

open scoped Classical in
/-- A family `σ` indexed by the Young diagrams in the `n × m` rectangle satisfies the **Pieri rule
for vertical strips** with special elements `d₁, …, dₙ` (indexed from `0`, so that `d i` is
`d_{i+1}`) if `σ_∅ = 1` and `d_r · σ_μ` is the sum of the `σ_ν` over the diagrams `ν` in the
rectangle for which `ν / μ` is a vertical strip with `r` cells.

The Schubert classes of the Grassmannian of `n`-planes in `ℂ^{n+m}` are the model, with `d_r` the
Chern classes of the dual of the tautological subbundle. -/
structure IsGrassmannianColumnPieri (σ : Set.Iic (YoungDiagram.rect n m) → A) (d : Fin n → A) :
    Prop where
  /-- The class of the empty diagram is the unit. -/
  apply_bot : σ ⊥ = 1
  /-- Multiplication by a special element adds the vertical strips inside the rectangle. -/
  mul_apply (i : Fin n) (μ : Set.Iic (YoungDiagram.rect n m)) :
    d i * σ μ = ∑ ν : Set.Iic (YoungDiagram.rect n m) with
      ν.val.IsVerticalStrip μ.val ∧ ν.val.card = μ.val.card + (i + 1), σ ν

variable {σ : Set.Iic (YoungDiagram.rect n m) → A}

open scoped Classical in
/-- The special element of degree `j + 1` is the class of the one-row diagram of that size. -/
theorem IsGrassmannianRowPieri.apply_rect {c : Fin m → A} (h : IsGrassmannianRowPieri σ c)
    (hn : 0 < n) (j : Fin m) :
    σ ⟨YoungDiagram.rect 1 (j + 1), YoungDiagram.le_rect_iff.mpr
      (by simpa using And.intro (Nat.succ_le_of_lt hn) (Nat.succ_le_of_lt j.isLt))⟩ = c j := by
  let μ : Set.Iic (YoungDiagram.rect n m) := ⟨YoungDiagram.rect 1 (j + 1),
    YoungDiagram.le_rect_iff.mpr
      (by simpa using And.intro (Nat.succ_le_of_lt hn) (Nat.succ_le_of_lt j.isLt))⟩
  have heq : (univ.filter fun ν : Set.Iic (YoungDiagram.rect n m) ↦
      ν.val.InterlacedBy ⊥ ∧ ν.val.card = j + 1) = {μ} := by
    ext ν
    simpa only [mem_filter, mem_univ, true_and, mem_singleton, Subtype.ext_iff, μ] using
      (YoungDiagram.interlacedBy_bot_and_card_eq_iff (μ := ν.val) (k := j + 1))
  simpa only [h.apply_bot, mul_one, Set.Iic.coe_bot, YoungDiagram.card_bot, zero_add, heq,
    sum_singleton] using
    (h.mul_apply j ⊥).symm

open scoped Classical in
/-- The special element of degree `i + 1` is the class of the one-column diagram of that size. -/
theorem IsGrassmannianColumnPieri.apply_rect {d : Fin n → A} (h : IsGrassmannianColumnPieri σ d)
    (hm : 0 < m) (i : Fin n) :
    σ ⟨YoungDiagram.rect (i + 1) 1, YoungDiagram.le_rect_iff.mpr
      (by simpa using And.intro (Nat.succ_le_of_lt i.isLt) (Nat.succ_le_of_lt hm))⟩ = d i := by
  let μ : Set.Iic (YoungDiagram.rect n m) := ⟨YoungDiagram.rect (i + 1) 1,
    YoungDiagram.le_rect_iff.mpr
      (by simpa using And.intro (Nat.succ_le_of_lt i.isLt) (Nat.succ_le_of_lt hm))⟩
  have heq : (univ.filter fun ν : Set.Iic (YoungDiagram.rect n m) ↦
      ν.val.IsVerticalStrip ⊥ ∧ ν.val.card = i + 1) = {μ} := by
    ext ν
    simpa only [mem_filter, mem_univ, true_and, mem_singleton, Subtype.ext_iff, μ] using
      (YoungDiagram.isVerticalStrip_bot_and_card_eq_iff (μ := ν.val) (k := i + 1))
  simpa only [h.apply_bot, mul_one, Set.Iic.coe_bot, YoungDiagram.card_bot, zero_add, heq,
    sum_singleton] using
    (h.mul_apply i ⊥).symm

variable {B F : Type*} [Semiring B] [FunLike F A B] [RingHomClass F A B]

/-- Ring homomorphisms preserve the Pieri rule for horizontal strips. -/
theorem IsGrassmannianRowPieri.map {c : Fin m → A} (h : IsGrassmannianRowPieri σ c) (f : F) :
    IsGrassmannianRowPieri (fun μ ↦ f (σ μ)) (fun j ↦ f (c j)) where
  apply_bot := by rw [h.apply_bot, map_one]
  mul_apply j μ := by rw [← map_mul, h.mul_apply, map_sum]

/-- Ring homomorphisms preserve the Pieri rule for vertical strips. -/
theorem IsGrassmannianColumnPieri.map {d : Fin n → A} (h : IsGrassmannianColumnPieri σ d)
    (f : F) : IsGrassmannianColumnPieri (fun μ ↦ f (σ μ)) (fun i ↦ f (d i)) where
  apply_bot := by rw [h.apply_bot, map_one]
  mul_apply i μ := by rw [← map_mul, h.mul_apply, map_sum]

end Defs

/-! ### The Pieri rules and Giambelli's formula in the quotient -/

variable {R : Type*} [CommRing R]

open scoped Classical in
/-- A sum of Schur classes over partitions of `N` is the sum over the diagrams with `N` cells in the
rectangle: the other classes vanish. -/
private theorem sum_mk_symmetricDiagramSchurPoly_ofPartition (N : ℕ) (P : YoungDiagram → Prop) :
    ∑ ρ : N.Partition with P (.ofPartition ρ), Ideal.Quotient.mk (grassmannianIdeal n m R)
        (symmetricDiagramSchurPoly n R (.ofPartition ρ)) =
      ∑ ν : Set.Iic (YoungDiagram.rect n m) with P ν.val ∧ ν.val.card = N,
        grassmannianSchurBasis n m R ν := by
  symm
  refine sum_of_injOn (fun ν ↦ if h : ν.val.card = N then ν.val.toPartition h else default)
    ?_ ?_ ?_ ?_
  · intro μ hμ ν hν h
    simp only [coe_filter, mem_univ, true_and, Set.mem_ofPred_eq] at hμ hν
    simp only [hμ.2, hν.2, dite_true] at h
    exact Subtype.ext (by simpa using congrArg YoungDiagram.ofPartition h)
  · intro ν hν
    simp only [coe_filter, mem_univ, true_and, Set.mem_ofPred_eq] at hν ⊢
    simpa [hν.2] using hν.1
  · intro ρ hρ hν
    refine mk_symmetricDiagramSchurPoly_eq_zero fun hrect ↦ hν ⟨⟨.ofPartition ρ, hrect⟩, ?_, ?_⟩
    · simpa using hρ
    · simp
  · intro ν hν
    simp only [mem_filter, mem_univ, true_and] at hν
    simp [hν.2]

variable (n m R) in
/-- **The Pieri rule in the Grassmannian quotient**: multiplying a rectangular Schur class by the
class of `h_r` adds the horizontal strips with `r` cells inside the rectangle. -/
theorem isGrassmannianRowPieri_grassmannianSchurBasis :
    IsGrassmannianRowPieri (grassmannianSchurBasis n m R)
      (fun j ↦ Ideal.Quotient.mk (grassmannianIdeal n m R) (symmetricHsymm (Fin n) R (j + 1))) where
  apply_bot := by simp
  mul_apply j μ := by
    classical
    rw [← sum_mk_symmetricDiagramSchurPoly_ofPartition (R := R) _ (·.InterlacedBy μ.val),
      grassmannianSchurBasis_apply, ← map_mul, ← map_sum]
    congr 1
    refine Subtype.ext ?_
    push_cast
    convert hsymm_mul_diagramSchurPoly (R := R) (N := n) μ.val (j + 1)

variable (n m R) in
/-- **The dual Pieri rule in the Grassmannian quotient**: multiplying a rectangular Schur class by
the class of `e_r` adds the vertical strips with `r` cells inside the rectangle. -/
theorem isGrassmannianColumnPieri_grassmannianSchurBasis :
    IsGrassmannianColumnPieri (grassmannianSchurBasis n m R)
      (fun i ↦ Ideal.Quotient.mk (grassmannianIdeal n m R) (symmetricEsymm (Fin n) R (i + 1))) where
  apply_bot := by simp
  mul_apply i μ := by
    classical
    rw [← sum_mk_symmetricDiagramSchurPoly_ofPartition (R := R) _ (·.IsVerticalStrip μ.val),
      grassmannianSchurBasis_apply, ← map_mul, ← map_sum]
    congr 1
    refine Subtype.ext ?_
    push_cast
    convert esymm_mul_diagramSchurPoly (R := R) (N := n) μ.val (i + 1)

/-- The class of `h_k` in the quotient, for every integer `k`: it is `1` for `k = 0`, and vanishes
for `k < 0` and for `k > m`. -/
private theorem mk_hsymmInt (k : ℤ) :
    Ideal.Quotient.mk (grassmannianIdeal n m R)
        (⟨hsymmInt (Fin n) R k, (mem_symmetricSubalgebra _).mpr (hsymmInt_isSymmetric k)⟩ :
          symmetricSubalgebra (Fin n) R) =
      elementaryCoefficient (fun j : Fin m ↦ Ideal.Quotient.mk (grassmannianIdeal n m R)
        (symmetricHsymm (Fin n) R (j + 1))) k := by
  rcases lt_or_ge k 0 with hk | hk
  · rw [elementaryCoefficient_of_neg _ hk, ← map_zero (Ideal.Quotient.mk _)]
    exact congrArg _ (Subtype.ext (by simp [hsymmInt_of_neg hk]))
  lift k to ℕ using hk
  have hcoe : (⟨hsymmInt (Fin n) R k, (mem_symmetricSubalgebra _).mpr (hsymmInt_isSymmetric _)⟩ :
      symmetricSubalgebra (Fin n) R) = symmetricHsymm (Fin n) R k := Subtype.ext (by simp)
  rw [hcoe]
  rcases k with _ | k
  · simp
  rcases lt_or_ge k m with hk | hk
  · exact_mod_cast (elementaryCoefficient_succ (fun j : Fin m ↦ Ideal.Quotient.mk
      (grassmannianIdeal n m R) (symmetricHsymm (Fin n) R (j + 1))) ⟨k, hk⟩).symm
  · rw [elementaryCoefficient_eq_zero _ (by omega), Ideal.Quotient.eq_zero_iff_mem]
    exact symmetricHsymm_mem_grassmannianIdeal (by omega)

/-- **Giambelli's formula in the Grassmannian quotient**: the class of `s_μ` is
`det (c_{μᵢ - i + j})`, where `c_k` is the class of `h_k` for `0 ≤ k ≤ m` and `0` otherwise. It
holds for every diagram `μ`, and both sides vanish when `μ` is not contained in the rectangle. -/
theorem mk_symmetricDiagramSchurPoly_eq_det_hsymm (μ : YoungDiagram) {r : ℕ}
    (hr : μ.colLen 0 ≤ r) :
    Ideal.Quotient.mk (grassmannianIdeal n m R) (symmetricDiagramSchurPoly n R μ) =
      (Matrix.of fun i j : Fin r ↦ elementaryCoefficient (fun j : Fin m ↦
        Ideal.Quotient.mk (grassmannianIdeal n m R) (symmetricHsymm (Fin n) R (j + 1)))
          ((μ.rowLen i : ℤ) - (i : ℕ) + (j : ℕ))).det := by
  rw [symmetricDiagramSchurPoly_eq_det_hsymmInt n μ hr,
    RingHom.map_det (S := symmetricSubalgebra (Fin n) R ⧸ grassmannianIdeal n m R)]
  congr 1
  ext i j : 1
  rw [RingHom.mapMatrix_apply, Matrix.map_apply, Matrix.of_apply, Matrix.of_apply]
  exact mk_hsymmInt _

/-- **The dual Giambelli formula in the Grassmannian quotient**: the class of `s_μ` is
`det (d_{μ'ᵢ - i + j})`, where `d_k` is the class of `e_k` for `0 ≤ k ≤ n` and `0` otherwise, and
`μ'` lists the column lengths of `μ`. -/
theorem mk_symmetricDiagramSchurPoly_eq_det_esymm (μ : YoungDiagram) {r : ℕ}
    (hr : μ.rowLen 0 ≤ r) :
    Ideal.Quotient.mk (grassmannianIdeal n m R) (symmetricDiagramSchurPoly n R μ) =
      (Matrix.of fun i j : Fin r ↦ elementaryCoefficient (fun i : Fin n ↦
        Ideal.Quotient.mk (grassmannianIdeal n m R) (symmetricEsymm (Fin n) R (i + 1)))
          ((μ.colLen i : ℤ) - (i : ℕ) + (j : ℕ))).det := by
  rw [symmetricDiagramSchurPoly_eq_det_esymmInt n μ hr]
  exact RingHom.map_det_elementaryCoefficient (Ideal.Quotient.mk _) _
    (fun i j : Fin r ↦ (μ.colLen i : ℤ) - (i : ℕ) + (j : ℕ))

/-! ### The homomorphism defined by a Pieri rule -/

variable {A : Type*} [Semiring A] [Algebra R A] {σ : Set.Iic (YoungDiagram.rect n m) → A}

/-- The images of polynomial generators under a surjective substitution generate the quotient. -/
private theorem adjoin_range_mk_X
    (φ : MvPolynomial (Fin n) R →ₐ[R] symmetricSubalgebra (Fin n) R)
    (hφ : Function.Surjective φ) :
    Algebra.adjoin R (Set.range fun i ↦ Ideal.Quotient.mk (grassmannianIdeal n m R)
      (φ (X i))) = ⊤ := by
  let f := (Ideal.Quotient.mkₐ R (grassmannianIdeal n m R)).comp φ
  have hf : Function.Surjective f := (Ideal.Quotient.mkₐ_surjective R _).comp hφ
  have h := (Algebra.adjoin_image_eq_range f adjoin_range_X).trans
    ((AlgHom.range_eq_top f).mpr hf)
  rw [← Set.range_comp'] at h
  simpa [f] using h

/-- The classes of the `h_k` generate the Grassmannian quotient. -/
private theorem adjoin_range_mk_symmetricHsymm :
    Algebra.adjoin R (Set.range fun k : ℕ ↦ Ideal.Quotient.mk (grassmannianIdeal n m R)
      (symmetricHsymm (Fin n) R (k + 1))) = ⊤ := by
  have h := adjoin_range_mk_X (m := m) (hsymmAlgHom (Fin n) R n)
    (hsymmAlgHom_surjective (by simp))
  simp only [hsymmAlgHom_X] at h
  rw [eq_top_iff, ← h]
  exact Algebra.adjoin_mono (fun _ ⟨i, hi⟩ ↦ ⟨(i : ℕ), hi⟩)

/-- The classes of `e₁, …, eₙ` generate the Grassmannian quotient. -/
private theorem adjoin_range_mk_symmetricEsymm :
    Algebra.adjoin R (Set.range fun i : Fin n ↦ Ideal.Quotient.mk (grassmannianIdeal n m R)
      (symmetricEsymm (Fin n) R (i + 1))) = ⊤ := by
  simpa only [esymmAlgHom_X] using
    adjoin_range_mk_X (m := m) (esymmAlgHom (Fin n) R n) (esymmAlgHom_surjective R (by simp))

variable (R) in
/-- The linear map out of the Grassmannian quotient which sends the class of `s_μ` to `σ_μ`. -/
private def schurLift (σ : Set.Iic (YoungDiagram.rect n m) → A) :
    symmetricSubalgebra (Fin n) R ⧸ grassmannianIdeal n m R →ₗ[R] A :=
  (grassmannianSchurBasis n m R).constr ℕ σ

private theorem schurLift_basis (μ : Set.Iic (YoungDiagram.rect n m)) :
    schurLift R σ (grassmannianSchurBasis n m R μ) = σ μ :=
  Module.Basis.constr_basis _ _ _ _

private theorem schurLift_one (h1 : σ ⊥ = 1) : schurLift R σ 1 = 1 := by
  have h : grassmannianSchurBasis n m R ⊥ = 1 := by simp
  rw [← h, schurLift_basis, h1]

/-- If the linear map `s_μ ↦ σ_μ` turns multiplication by `a` on the Schur basis into
multiplication by some `b`, then `b` is the image of `a`, and it does so everywhere. -/
private theorem schurLift_mul (h1 : σ ⊥ = 1)
    {a : symmetricSubalgebra (Fin n) R ⧸ grassmannianIdeal n m R} {b : A}
    (h : ∀ μ, schurLift R σ (a * grassmannianSchurBasis n m R μ) = b * σ μ)
    (x : symmetricSubalgebra (Fin n) R ⧸ grassmannianIdeal n m R) :
    schurLift R σ (a * x) = schurLift R σ a * schurLift R σ x := by
  have hb : schurLift R σ a = b := by simpa [h1] using h ⊥
  have hlin : schurLift R σ ∘ₗ LinearMap.mulLeft R a =
      LinearMap.mulLeft R b ∘ₗ schurLift R σ :=
    (grassmannianSchurBasis n m R).ext fun μ ↦ by
      rw [LinearMap.comp_apply, LinearMap.mulLeft_apply, h, LinearMap.comp_apply,
        LinearMap.mulLeft_apply, schurLift_basis]
  rw [hb]
  exact LinearMap.congr_fun hlin x

namespace IsGrassmannianRowPieri

variable {c : Fin m → A}

private theorem schurLift_map_mul (h : IsGrassmannianRowPieri σ c)
    (x y : symmetricSubalgebra (Fin n) R ⧸ grassmannianIdeal n m R) :
    schurLift R σ (x * y) = schurLift R σ x * schurLift R σ y := by
  refine LinearMap.map_mul_of_adjoin_eq_top (schurLift R σ) adjoin_range_mk_symmetricHsymm
    (schurLift_one h.apply_bot) ?_ x y
  rintro _ ⟨k, rfl⟩ x
  rcases lt_or_ge k m with hk | hk
  · refine schurLift_mul h.apply_bot (b := c ⟨k, hk⟩) (fun μ ↦ ?_) x
    rw [(isGrassmannianRowPieri_grassmannianSchurBasis n m R).mul_apply ⟨k, hk⟩ μ, h.mul_apply,
      map_sum]
    simp only [schurLift_basis]
  · have h0 := Ideal.Quotient.eq_zero_iff_mem.mpr
      (symmetricHsymm_mem_grassmannianIdeal (n := n) (R := R) (by omega : m < k + 1))
    simp only [h0, zero_mul, map_zero]

variable (R) in
/-- **The Pieri rule determines the ring**: if `σ` satisfies the Pieri rule for horizontal strips
in the `n × m` rectangle, then `s_μ ↦ σ_μ` is a homomorphism of `R`-algebras out of
`Λₙ ⧸ (h_{m+1}, …, h_{m+n})`. -/
def algHom (h : IsGrassmannianRowPieri σ c) :
    symmetricSubalgebra (Fin n) R ⧸ grassmannianIdeal n m R →ₐ[R] A :=
  .ofLinearMap (schurLift R σ) (schurLift_one h.apply_bot) h.schurLift_map_mul

/-- The homomorphism defined by a Pieri rule sends the class of `s_μ` to `σ_μ`. -/
@[simp]
theorem algHom_mk_symmetricDiagramSchurPoly (h : IsGrassmannianRowPieri σ c)
    (μ : Set.Iic (YoungDiagram.rect n m)) :
    h.algHom R (Ideal.Quotient.mk _ (symmetricDiagramSchurPoly n R μ)) = σ μ := by
  rw [algHom, AlgHom.ofLinearMap_apply, ← grassmannianSchurBasis_apply, schurLift_basis]

/-- The homomorphism defined by a Pieri rule sends the class of `h_r` to the special element
`c_r`. -/
@[simp]
theorem algHom_mk_symmetricHsymm (h : IsGrassmannianRowPieri σ c) (j : Fin m) :
    h.algHom R (Ideal.Quotient.mk _ (symmetricHsymm (Fin n) R (j + 1))) = c j := by
  have h₁ := ((isGrassmannianRowPieri_grassmannianSchurBasis n m R).map (h.algHom R)).mul_apply j ⊥
  have h₂ := h.mul_apply j ⊥
  simp only [grassmannianSchurBasis_apply, algHom_mk_symmetricDiagramSchurPoly] at h₁
  rwa [← h₂, h.apply_bot, mul_one, mul_one] at h₁

variable (R) in
/-- **The Pieri rule for horizontal strips implies the one for vertical strips**, the special
elements being the images of the elementary symmetric polynomials. -/
theorem isGrassmannianColumnPieri (h : IsGrassmannianRowPieri σ c) :
    IsGrassmannianColumnPieri σ (fun i ↦
      h.algHom R (Ideal.Quotient.mk _ (symmetricEsymm (Fin n) R (i + 1)))) := by
  simpa using (isGrassmannianColumnPieri_grassmannianSchurBasis n m R).map (h.algHom R)

/-- An algebra homomorphism with the prescribed values on the Schur classes is the
homomorphism defined by the row Pieri rule. -/
theorem eq_algHom (h : IsGrassmannianRowPieri σ c)
    {f : symmetricSubalgebra (Fin n) R ⧸ grassmannianIdeal n m R →ₐ[R] A}
    (hf : ∀ μ : Set.Iic (YoungDiagram.rect n m),
      f (Ideal.Quotient.mk _ (symmetricDiagramSchurPoly n R μ)) = σ μ) :
    f = h.algHom R :=
  grassmannianAlgHom_ext fun μ ↦ (hf μ).trans (h.algHom_mk_symmetricDiagramSchurPoly μ).symm

end IsGrassmannianRowPieri

namespace IsGrassmannianColumnPieri

variable {d : Fin n → A}

private theorem schurLift_map_mul (h : IsGrassmannianColumnPieri σ d)
    (x y : symmetricSubalgebra (Fin n) R ⧸ grassmannianIdeal n m R) :
    schurLift R σ (x * y) = schurLift R σ x * schurLift R σ y := by
  refine LinearMap.map_mul_of_adjoin_eq_top (schurLift R σ) adjoin_range_mk_symmetricEsymm
    (schurLift_one h.apply_bot) ?_ x y
  rintro _ ⟨i, rfl⟩ x
  refine schurLift_mul h.apply_bot (b := d i) (fun μ ↦ ?_) x
  rw [(isGrassmannianColumnPieri_grassmannianSchurBasis n m R).mul_apply i μ, h.mul_apply, map_sum]
  simp only [schurLift_basis]

variable (R) in
/-- **The dual Pieri rule determines the ring**: if `σ` satisfies the Pieri rule for vertical
strips in the `n × m` rectangle, then `s_μ ↦ σ_μ` is a homomorphism of `R`-algebras out of
`Λₙ ⧸ (h_{m+1}, …, h_{m+n})`. -/
def algHom (h : IsGrassmannianColumnPieri σ d) :
    symmetricSubalgebra (Fin n) R ⧸ grassmannianIdeal n m R →ₐ[R] A :=
  .ofLinearMap (schurLift R σ) (schurLift_one h.apply_bot) h.schurLift_map_mul

/-- The homomorphism defined by a dual Pieri rule sends the class of `s_μ` to `σ_μ`. -/
@[simp]
theorem algHom_mk_symmetricDiagramSchurPoly (h : IsGrassmannianColumnPieri σ d)
    (μ : Set.Iic (YoungDiagram.rect n m)) :
    h.algHom R (Ideal.Quotient.mk _ (symmetricDiagramSchurPoly n R μ)) = σ μ := by
  rw [algHom, AlgHom.ofLinearMap_apply, ← grassmannianSchurBasis_apply, schurLift_basis]

/-- The homomorphism defined by a dual Pieri rule sends the class of `e_r` to the special element
`d_r`. -/
@[simp]
theorem algHom_mk_symmetricEsymm (h : IsGrassmannianColumnPieri σ d) (i : Fin n) :
    h.algHom R (Ideal.Quotient.mk _ (symmetricEsymm (Fin n) R (i + 1))) = d i := by
  have h₁ :=
    ((isGrassmannianColumnPieri_grassmannianSchurBasis n m R).map (h.algHom R)).mul_apply i ⊥
  have h₂ := h.mul_apply i ⊥
  simp only [grassmannianSchurBasis_apply, algHom_mk_symmetricDiagramSchurPoly] at h₁
  rwa [← h₂, h.apply_bot, mul_one, mul_one] at h₁

variable (R) in
/-- **The Pieri rule for vertical strips implies the one for horizontal strips**, the special
elements being the images of the complete homogeneous symmetric polynomials. -/
theorem isGrassmannianRowPieri (h : IsGrassmannianColumnPieri σ d) :
    IsGrassmannianRowPieri σ (fun j ↦
      h.algHom R (Ideal.Quotient.mk _ (symmetricHsymm (Fin n) R (j + 1)))) := by
  simpa using (isGrassmannianRowPieri_grassmannianSchurBasis n m R).map (h.algHom R)

/-- An algebra homomorphism with the prescribed values on the Schur classes is the
homomorphism defined by the column Pieri rule. -/
theorem eq_algHom (h : IsGrassmannianColumnPieri σ d)
    {f : symmetricSubalgebra (Fin n) R ⧸ grassmannianIdeal n m R →ₐ[R] A}
    (hf : ∀ μ : Set.Iic (YoungDiagram.rect n m),
      f (Ideal.Quotient.mk _ (symmetricDiagramSchurPoly n R μ)) = σ μ) :
    f = h.algHom R :=
  grassmannianAlgHom_ext fun μ ↦ (hf μ).trans (h.algHom_mk_symmetricDiagramSchurPoly μ).symm

end IsGrassmannianColumnPieri

/-! ### Giambelli's formula -/

section Giambelli

variable {A : Type*} [CommRing A] {σ : Set.Iic (YoungDiagram.rect n m) → A}

/-- **Pieri implies Giambelli**: a family satisfying the Pieri rule for horizontal strips in the
`n × m` rectangle is given by the determinants `σ_μ = det (c_{μᵢ - i + j})` in the special elements,
where `c₀ = 1` and `c_k = 0` for `k < 0` and `k > m`. The size of the determinant may be any number
at least the number of rows of `μ`. -/
theorem IsGrassmannianRowPieri.eq_det {c : Fin m → A} (h : IsGrassmannianRowPieri σ c)
    (μ : Set.Iic (YoungDiagram.rect n m)) {r : ℕ} (hr : μ.val.colLen 0 ≤ r) :
    σ μ = (Matrix.of fun i j : Fin r ↦
      elementaryCoefficient c ((μ.val.rowLen i : ℤ) - (i : ℕ) + (j : ℕ))).det := by
  rw [← h.algHom_mk_symmetricDiagramSchurPoly (R := ℤ) μ,
    mk_symmetricDiagramSchurPoly_eq_det_hsymm μ.val hr]
  simpa using RingHom.map_det_elementaryCoefficient (h.algHom ℤ).toRingHom
    (fun l : Fin m ↦ Ideal.Quotient.mk (grassmannianIdeal n m ℤ)
      (symmetricHsymm (Fin n) ℤ (l + 1)))
    (fun i j : Fin r ↦ (μ.val.rowLen i : ℤ) - (i : ℕ) + (j : ℕ))

/-- **The dual Pieri rule implies the dual Giambelli formula**: a family satisfying the Pieri rule
for vertical strips in the `n × m` rectangle is given by the determinants
`σ_μ = det (d_{μ'ᵢ - i + j})` in the special elements, where `μ'` lists the column lengths of `μ`,
`d₀ = 1`, and `d_k = 0` for `k < 0` and `k > n`. The size of the determinant may be any number at
least the number of columns of `μ`. -/
theorem IsGrassmannianColumnPieri.eq_det {d : Fin n → A} (h : IsGrassmannianColumnPieri σ d)
    (μ : Set.Iic (YoungDiagram.rect n m)) {r : ℕ} (hr : μ.val.rowLen 0 ≤ r) :
    σ μ = (Matrix.of fun i j : Fin r ↦
      elementaryCoefficient d ((μ.val.colLen i : ℤ) - (i : ℕ) + (j : ℕ))).det := by
  rw [← h.algHom_mk_symmetricDiagramSchurPoly (R := ℤ) μ,
    mk_symmetricDiagramSchurPoly_eq_det_esymm μ.val hr]
  simpa using RingHom.map_det_elementaryCoefficient (h.algHom ℤ).toRingHom
    (fun l : Fin n ↦ Ideal.Quotient.mk (grassmannianIdeal n m ℤ)
      (symmetricEsymm (Fin n) ℤ (l + 1)))
    (fun i j : Fin r ↦ (μ.val.colLen i : ℤ) - (i : ℕ) + (j : ℕ))

end Giambelli

/-! ### Algebras with a basis satisfying a Pieri rule -/

section Equiv

variable {b : Module.Basis (Set.Iic (YoungDiagram.rect n m)) R A}

/-- An algebra homomorphism out of the Grassmannian quotient which sends the Schur classes to a
basis is bijective. -/
private theorem bijective_of_apply_mk_symmetricDiagramSchurPoly
    {f : symmetricSubalgebra (Fin n) R ⧸ grassmannianIdeal n m R →ₐ[R] A}
    (hf : ∀ μ : Set.Iic (YoungDiagram.rect n m),
      f (Ideal.Quotient.mk _ (symmetricDiagramSchurPoly n R μ)) = b μ) :
    Function.Bijective f := by
  have h : f.toLinearMap = ((grassmannianSchurBasis n m R).equiv b (.refl _)).toLinearMap :=
    (grassmannianSchurBasis n m R).ext fun μ ↦ by
      rw [LinearEquiv.coe_toLinearMap, Module.Basis.equiv_apply, grassmannianSchurBasis_apply]
      simpa only [AlgHom.toLinearMap_apply, Equiv.refl_apply] using hf μ
  rw [← AlgHom.coe_toLinearMap, h]
  exact LinearEquiv.bijective _

/-- **An algebra with a basis satisfying the Pieri rule for horizontal strips is the Grassmannian
quotient** `Λₙ ⧸ (h_{m+1}, …, h_{m+n})`, by the isomorphism matching the basis with the Schur
classes. -/
def IsGrassmannianRowPieri.algEquiv {c : Fin m → A} (h : IsGrassmannianRowPieri b c) :
    (symmetricSubalgebra (Fin n) R ⧸ grassmannianIdeal n m R) ≃ₐ[R] A :=
  .ofBijective (h.algHom R)
    (bijective_of_apply_mk_symmetricDiagramSchurPoly h.algHom_mk_symmetricDiagramSchurPoly)

/-- The isomorphism defined by a Pieri rule and a basis is the homomorphism defined by the Pieri
rule. -/
@[simp]
theorem IsGrassmannianRowPieri.algEquiv_apply {c : Fin m → A} (h : IsGrassmannianRowPieri b c)
    (x : symmetricSubalgebra (Fin n) R ⧸ grassmannianIdeal n m R) :
    h.algEquiv x = h.algHom R x :=
  AlgEquiv.ofBijective_apply _ _ x

/-- The inverse of the row Pieri isomorphism sends a basis element to its Schur class. -/
@[simp]
theorem IsGrassmannianRowPieri.algEquiv_symm_apply_basis {c : Fin m → A}
    (h : IsGrassmannianRowPieri b c) (μ : Set.Iic (YoungDiagram.rect n m)) :
    h.algEquiv.symm (b μ) = Ideal.Quotient.mk _ (symmetricDiagramSchurPoly n R μ) := by
  rw [AlgEquiv.symm_apply_eq, h.algEquiv_apply, h.algHom_mk_symmetricDiagramSchurPoly]

/-- The inverse of the row Pieri isomorphism sends a special element to its
complete homogeneous symmetric class. -/
@[simp]
theorem IsGrassmannianRowPieri.algEquiv_symm_apply_special {c : Fin m → A}
    (h : IsGrassmannianRowPieri b c) (j : Fin m) :
    h.algEquiv.symm (c j) = Ideal.Quotient.mk _ (symmetricHsymm (Fin n) R (j + 1)) := by
  rw [AlgEquiv.symm_apply_eq, h.algEquiv_apply, h.algHom_mk_symmetricHsymm]

/-- **An algebra with a basis satisfying the Pieri rule for vertical strips is the Grassmannian
quotient** `Λₙ ⧸ (h_{m+1}, …, h_{m+n})`, by the isomorphism matching the basis with the Schur
classes. -/
def IsGrassmannianColumnPieri.algEquiv {d : Fin n → A} (h : IsGrassmannianColumnPieri b d) :
    (symmetricSubalgebra (Fin n) R ⧸ grassmannianIdeal n m R) ≃ₐ[R] A :=
  .ofBijective (h.algHom R)
    (bijective_of_apply_mk_symmetricDiagramSchurPoly h.algHom_mk_symmetricDiagramSchurPoly)

/-- The isomorphism defined by a dual Pieri rule and a basis is the homomorphism defined by the
dual Pieri rule. -/
@[simp]
theorem IsGrassmannianColumnPieri.algEquiv_apply {d : Fin n → A}
    (h : IsGrassmannianColumnPieri b d)
    (x : symmetricSubalgebra (Fin n) R ⧸ grassmannianIdeal n m R) :
    h.algEquiv x = h.algHom R x :=
  AlgEquiv.ofBijective_apply _ _ x

/-- The inverse of the column Pieri isomorphism sends a basis element to its Schur class. -/
@[simp]
theorem IsGrassmannianColumnPieri.algEquiv_symm_apply_basis {d : Fin n → A}
    (h : IsGrassmannianColumnPieri b d) (μ : Set.Iic (YoungDiagram.rect n m)) :
    h.algEquiv.symm (b μ) = Ideal.Quotient.mk _ (symmetricDiagramSchurPoly n R μ) := by
  rw [AlgEquiv.symm_apply_eq, h.algEquiv_apply, h.algHom_mk_symmetricDiagramSchurPoly]

/-- The inverse of the column Pieri isomorphism sends a special element to its
elementary symmetric class. -/
@[simp]
theorem IsGrassmannianColumnPieri.algEquiv_symm_apply_special {d : Fin n → A}
    (h : IsGrassmannianColumnPieri b d) (i : Fin n) :
    h.algEquiv.symm (d i) = Ideal.Quotient.mk _ (symmetricEsymm (Fin n) R (i + 1)) := by
  rw [AlgEquiv.symm_apply_eq, h.algEquiv_apply, h.algHom_mk_symmetricEsymm]

end Equiv

end TauCeti
