/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.GradedAlgebra.RingHom
public import TauCeti.RepresentationTheory.KLR.Cyclotomic.BaseChange.Basic
public import TauCeti.RepresentationTheory.KLR.CoefficientGrading
public import TauCeti.RepresentationTheory.KLR.Cyclotomic.Grading
import TauCeti.Algebra.Module.GradedModule.HomogeneousGenerators
import TauCeti.RepresentationTheory.KLR.Cyclotomic.Finite
import TauCeti.RingTheory.GradedAlgebra.Homogeneous.Quotient
import TauCeti.RingTheory.TwoSidedIdeal.Homogeneous

/-!
# Grading cyclotomic quiver Hecke algebras over a graded coefficient ring

Let the coefficient ring `B` be graded by `𝓑 : ℤ → σ`, and let the parameters be homogeneous
over `𝓑` (`TauCeti.KLR.Parameters.IsHomogeneousOver`), so that the quiver Hecke algebra `R_B(P)`
is graded by total degree (`TauCeti.KLR.QuiverHeckeAlgebra.totalGradedPiece`). The cyclotomic
generators `y₁ ^ Λ(i₁) e(i)` are words in coloured generators, of total degree
`2 Λ(i₁) d_(i₁)`, so the cyclotomic ideal is homogeneous and the total grading descends to the
cyclotomic quotient `R^Λ_B(P)`: its piece of degree `d` is the image of the piece of degree `d`
of `R_B(P)`. The coefficient ring acts by a graded action, and the quotient map is a graded ring
homomorphism (`TauCeti.KLR.CyclotomicQuiverHeckeAlgebra.mkGradedRingHom`), so it commutes with
the homogeneous projections (`GradedRingHom.map_directSumDecompose`).

When `B` sits in degree `0` these are the pieces
`TauCeti.KLR.CyclotomicQuiverHeckeAlgebra.gradedPiece` of the grading for homogeneous parameters
(`TauCeti.KLR.CyclotomicQuiverHeckeAlgebra.toAddSubgroup_gradedPiece`). The point of a graded
base is that it allows lower terms of the parameter polynomials, as for the universal ring of
filtered parameters graded by the missing degrees of its lower coefficients. Kang and Kashiwara
prove their projectivity theorem for cyclotomic quotients over such a nonnegatively graded base.

## Main results

* `TauCeti.KLR.QuiverHeckeAlgebra.isHomogeneous_cyclotomicIdeal_totalGradedPiece`: the cyclotomic
  ideal is homogeneous for the total grading.
* `TauCeti.KLR.CyclotomicQuiverHeckeAlgebra.totalGradedPiece`: the images of the total-degree
  pieces in the cyclotomic quotient.
* `TauCeti.KLR.CyclotomicQuiverHeckeAlgebra.isInternal_totalGradedPiece`: they grade the cyclotomic
  quotient, giving `instGradedRingTotalGradedPiece`.
* `TauCeti.KLR.CyclotomicQuiverHeckeAlgebra.mkGradedRingHom`: the quotient map as a graded ring
  homomorphism.
* `TauCeti.KLR.CyclotomicQuiverHeckeAlgebra.liftGradedRingHom`: its graded universal property, a
  graded ring homomorphism killing the cyclotomic ideal descends to the cyclotomic quotient.
* `TauCeti.KLR.CyclotomicQuiverHeckeAlgebra.exists_forall_lt_totalGradedPiece_eq_bot`: over a
  nonnegatively graded base the cyclotomic quotient vanishes in sufficiently negative degrees.

## References

* S.-J. Kang and M. Kashiwara, *Categorification of highest weight modules via
  Khovanov–Lauda–Rouquier algebras*, §3, (3.1), and §4, for cyclotomic quiver Hecke algebras over
  a graded commutative base ring.
-/

public section

noncomputable section

namespace TauCeti.KLR

variable {I B σ : Type*} [Fintype I] [DecidableEq I] [CommRing B] [SetLike σ B]
  {A : SymmetrizableDatum I} {P : Parameters A B} {𝓑 : ℤ → σ} {n : ℕ} {Λ : I → ℕ}

namespace QuiverHeckeAlgebra

/-- For parameters homogeneous over `𝓑`, the cyclotomic ideal is homogeneous for the total
grading: its generators `y₁ ^ Λ(i₁) e(i)` are homogeneous. -/
theorem isHomogeneous_cyclotomicIdeal_totalGradedPiece [AddSubmonoidClass σ B] [GradedRing 𝓑]
    [Fact (P.IsHomogeneousOver 𝓑)] :
    (cyclotomicIdeal P n Λ).asIdeal.IsHomogeneous (totalGradedPiece P 𝓑 n) := by
  rw [cyclotomicIdeal_def]
  refine TwoSidedIdeal.homogeneous_span _ ?_
  rintro _ ⟨r, _, i, rfl⟩
  exact ⟨_, y_pow_mul_e_mem_totalGradedPiece r i _⟩

end QuiverHeckeAlgebra

namespace CyclotomicQuiverHeckeAlgebra

open QuiverHeckeAlgebra

/-! ### The pieces -/

section Pieces

variable (P 𝓑 n Λ) in
/-- The piece of total degree `d` of the cyclotomic quotient over a graded coefficient ring: the
image of the corresponding piece of the quiver Hecke algebra. For parameters homogeneous over `𝓑`
these pieces grade the cyclotomic quotient
(`TauCeti.KLR.CyclotomicQuiverHeckeAlgebra.isInternal_totalGradedPiece`). -/
def totalGradedPiece (d : ℤ) : AddSubgroup (CyclotomicQuiverHeckeAlgebra P n Λ) :=
  (QuiverHeckeAlgebra.totalGradedPiece P 𝓑 n d).map
    (mkAlgHom (P := P) (n := n) (Λ := Λ)).toAddMonoidHom

variable (P 𝓑 n Λ) in
/-- A cyclotomic total-degree piece is the image of the ambient total-degree piece. -/
theorem totalGradedPiece_def (d : ℤ) :
    totalGradedPiece P 𝓑 n Λ d =
      (QuiverHeckeAlgebra.totalGradedPiece P 𝓑 n d).map
        (mkAlgHom (P := P) (n := n) (Λ := Λ)).toAddMonoidHom :=
  (rfl)

/-- A cyclotomic element of total degree `d` has a quiver Hecke representative of total
degree `d`. -/
@[simp]
theorem mem_totalGradedPiece_iff {d : ℤ} {x : CyclotomicQuiverHeckeAlgebra P n Λ} :
    x ∈ totalGradedPiece P 𝓑 n Λ d ↔
      ∃ a ∈ QuiverHeckeAlgebra.totalGradedPiece P 𝓑 n d, mkAlgHom a = x :=
  AddSubgroup.mem_map

/-- The quotient map preserves the total degree. -/
theorem mkAlgHom_mem_totalGradedPiece {d : ℤ} {a : QuiverHeckeAlgebra P n}
    (ha : a ∈ QuiverHeckeAlgebra.totalGradedPiece P 𝓑 n d) :
    mkAlgHom (Λ := Λ) a ∈ totalGradedPiece P 𝓑 n Λ d :=
  AddSubgroup.mem_map_of_mem _ ha

/-- A coefficient of degree `a` lies in the cyclotomic piece of degree `a`. -/
theorem algebraMap_mem_totalGradedPiece {a : ℤ} {b : B} (hb : b ∈ 𝓑 a) :
    algebraMap B (CyclotomicQuiverHeckeAlgebra P n Λ) b ∈ totalGradedPiece P 𝓑 n Λ a := by
  rw [← mkAlgHom.commutes b]
  exact mkAlgHom_mem_totalGradedPiece (QuiverHeckeAlgebra.algebraMap_mem_totalGradedPiece hb)

/-- The coefficient ring acts on the cyclotomic total-degree pieces by a graded action. -/
instance [SetLike.GradedMul 𝓑] : SetLike.GradedSMul 𝓑 (totalGradedPiece P 𝓑 n Λ) where
  smul_mem _ _ _ _ hb hx := by
    obtain ⟨a, ha, rfl⟩ := mem_totalGradedPiece_iff.mp hx
    rw [← _root_.map_smul]
    exact mkAlgHom_mem_totalGradedPiece (smul_mem_totalGradedPiece hb ha)

/-- Multiplication in the cyclotomic quotient adds total degrees. -/
instance [SetLike.GradedMonoid 𝓑] : SetLike.GradedMonoid (totalGradedPiece P 𝓑 n Λ) where
  one_mem := by
    simpa using mkAlgHom_mem_totalGradedPiece (Λ := Λ)
      (SetLike.one_mem_graded (QuiverHeckeAlgebra.totalGradedPiece P 𝓑 n))
  mul_mem _ _ _ _ hx hy := by
    obtain ⟨a, ha, rfl⟩ := mem_totalGradedPiece_iff.mp hx
    obtain ⟨b, hb, rfl⟩ := mem_totalGradedPiece_iff.mp hy
    rw [← map_mul]
    exact mkAlgHom_mem_totalGradedPiece (SetLike.mul_mem_graded ha hb)

variable (P 𝓑 n Λ) in
/-- Over a coefficient ring concentrated in degree `0`, the cyclotomic total-degree pieces are the
homogeneous pieces `TauCeti.KLR.CyclotomicQuiverHeckeAlgebra.gradedPiece`. -/
theorem toAddSubgroup_gradedPiece (h𝓑 : ∀ a (b : B), b ∈ 𝓑 a ↔ a = 0 ∨ b = 0) (d : ℤ) :
    (gradedPiece P n Λ d).toAddSubgroup = totalGradedPiece P 𝓑 n Λ d := by
  rw [gradedPiece_def, Submodule.map_toAddSubgroup,
    QuiverHeckeAlgebra.toAddSubgroup_gradedPiece P 𝓑 n h𝓑, totalGradedPiece_def]
  -- Both additive maps are the quotient map.
  exact congrArg (AddSubgroup.map · _) (AddMonoidHom.ext fun _ => rfl)

variable (Λ) in
/-- The quotient map to the cyclotomic quotient as a graded ring homomorphism for the total
gradings. It commutes with the homogeneous projections
(`GradedRingHom.map_directSumDecompose`). -/
def mkGradedRingHom :
    QuiverHeckeAlgebra.totalGradedPiece P 𝓑 n →+*ᵍ totalGradedPiece P 𝓑 n Λ where
  __ := (mkAlgHom : QuiverHeckeAlgebra P n →ₐ[B] CyclotomicQuiverHeckeAlgebra P n Λ).toRingHom
  map_mem := mkAlgHom_mem_totalGradedPiece

@[simp]
theorem mkGradedRingHom_apply (a : QuiverHeckeAlgebra P n) :
    mkGradedRingHom (𝓑 := 𝓑) Λ a = mkAlgHom a := (rfl)

/-- The underlying ring hom of the graded quotient map is the quotient map. -/
@[simp]
theorem mkGradedRingHom_toRingHom :
    (mkGradedRingHom (P := P) (𝓑 := 𝓑) (n := n) Λ).toRingHom = mkAlgHom.toRingHom :=
  (rfl)

section CoefficientChange

variable {C τ : Type*} [CommRing C] [SetLike τ C] {P' : Parameters A C} {𝒞 : ℤ → τ}

/-- A degree-preserving coefficient change induces a graded ring homomorphism on cyclotomic
quotients with their total gradings. -/
def mapTotalGradedRingHom (f : B →+* C) (hP : P.map f = P')
    (hf : ∀ a, ∀ b ∈ 𝓑 a, f b ∈ 𝒞 a) :
    totalGradedPiece P 𝓑 n Λ →+*ᵍ totalGradedPiece P' 𝒞 n Λ where
  __ := map f hP
  map_mem hx := by
    obtain ⟨a, ha, rfl⟩ := mem_totalGradedPiece_iff.mp hx
    rw [map_mkAlgHom]
    exact mkAlgHom_mem_totalGradedPiece
      (QuiverHeckeAlgebra.map_mem_totalGradedPiece f hP hf ha)

@[simp]
theorem mapTotalGradedRingHom_toRingHom (f : B →+* C) (hP : P.map f = P')
    (hf : ∀ a, ∀ b ∈ 𝓑 a, f b ∈ 𝒞 a) :
    (mapTotalGradedRingHom (n := n) (Λ := Λ) f hP hf).toRingHom = map f hP := (rfl)

@[simp]
theorem mapTotalGradedRingHom_apply (f : B →+* C) (hP : P.map f = P')
    (hf : ∀ a, ∀ b ∈ 𝓑 a, f b ∈ 𝒞 a) (x : CyclotomicQuiverHeckeAlgebra P n Λ) :
    mapTotalGradedRingHom f hP hf x = map f hP x := (rfl)

end CoefficientChange

section GradedLift

variable {C τ : Type*} [Semiring C] [SetLike τ C] {𝒞 : ℤ → τ}

/-- **Graded universal property of the cyclotomic quotient.** A graded ring homomorphism killing
the cyclotomic ideal descends to a graded ring homomorphism from the cyclotomic quotient. -/
def liftGradedRingHom (f : QuiverHeckeAlgebra.totalGradedPiece P 𝓑 n →+*ᵍ 𝒞)
    (hf : ∀ z ∈ cyclotomicIdeal P n Λ, f z = 0) : totalGradedPiece P 𝓑 n Λ →+*ᵍ 𝒞 where
  __ := liftRingHom f.toRingHom hf
  map_mem hx := by
    obtain ⟨a, ha, rfl⟩ := mem_totalGradedPiece_iff.mp hx
    simpa using f.map_mem ha

@[simp]
theorem liftGradedRingHom_mkAlgHom (f : QuiverHeckeAlgebra.totalGradedPiece P 𝓑 n →+*ᵍ 𝒞)
    (hf : ∀ z ∈ cyclotomicIdeal P n Λ, f z = 0) (z : QuiverHeckeAlgebra P n) :
    liftGradedRingHom f hf (mkAlgHom z) = f z :=
  liftRingHom_mkAlgHom f.toRingHom hf z

/-- The underlying ring hom of the graded lift is the ungraded lift. -/
@[simp]
theorem liftGradedRingHom_toRingHom (f : QuiverHeckeAlgebra.totalGradedPiece P 𝓑 n →+*ᵍ 𝒞)
    (hf : ∀ z ∈ cyclotomicIdeal P n Λ, f z = 0) :
    (liftGradedRingHom f hf).toRingHom = liftRingHom f.toRingHom hf := (rfl)

/-- The graded lift composed with the graded quotient map is the original map. -/
@[simp]
theorem liftGradedRingHom_comp_mkGradedRingHom
    (f : QuiverHeckeAlgebra.totalGradedPiece P 𝓑 n →+*ᵍ 𝒞)
    (hf : ∀ z ∈ cyclotomicIdeal P n Λ, f z = 0) :
    (liftGradedRingHom f hf).comp (mkGradedRingHom Λ) = f := by
  ext z
  simp [GradedRingHom.comp_apply]

/-- A graded ring homomorphism from the cyclotomic quotient is determined by its composite with
the graded quotient map. -/
theorem liftGradedRingHom_unique (f : QuiverHeckeAlgebra.totalGradedPiece P 𝓑 n →+*ᵍ 𝒞)
    (hf : ∀ z ∈ cyclotomicIdeal P n Λ, f z = 0) (g : totalGradedPiece P 𝓑 n Λ →+*ᵍ 𝒞)
    (hg : g.comp (mkGradedRingHom Λ) = f) : g = liftGradedRingHom f hf :=
  (GradedRingHom.cancel_right (f := mkGradedRingHom Λ) mkAlgHom_surjective).mp
    (hg.trans (liftGradedRingHom_comp_mkGradedRingHom f hf).symm)

end GradedLift

variable [SetLike.GradedOne 𝓑]

/-- Sequence idempotents have total degree `0` in the cyclotomic quotient. -/
theorem mkAlgHom_e_mem_totalGradedPiece (i : Fin n → I) :
    mkAlgHom (Λ := Λ) (e (P := P) i) ∈ totalGradedPiece P 𝓑 n Λ 0 :=
  mkAlgHom_mem_totalGradedPiece (e_mem_totalGradedPiece i)

/-- A coloured cyclotomic dot has total degree `2d_(iᵣ)`. -/
theorem mkAlgHom_y_mul_mkAlgHom_e_mem_totalGradedPiece (r : Fin n) (i : Fin n → I) :
    mkAlgHom (Λ := Λ) (y (P := P) r) * mkAlgHom (e i) ∈
      totalGradedPiece P 𝓑 n Λ (2 * A.symmetrizer (i r)) := by
  rw [← map_mul]
  exact mkAlgHom_mem_totalGradedPiece (y_mul_e_mem_totalGradedPiece r i)

/-- A coloured cyclotomic crossing has the total degree of its ambient crossing. -/
theorem mkAlgHom_psi_mul_mkAlgHom_e_mem_totalGradedPiece (r : Fin (n - 1)) (i : Fin n → I) :
    mkAlgHom (Λ := Λ) (psi (P := P) r) * mkAlgHom (e i) ∈
      totalGradedPiece P 𝓑 n Λ (A.crossingDegree (i ⟨r, by omega⟩) (i ⟨r + 1, by omega⟩)) := by
  rw [← map_mul]
  exact mkAlgHom_mem_totalGradedPiece (psi_mul_e_mem_totalGradedPiece r i)

end Pieces

/-! ### The decomposition -/

section Decomposition

variable [AddSubmonoidClass σ B] [GradedRing 𝓑]

variable (P 𝓑 n Λ) in
/-- **Cyclotomic quiver Hecke algebras over a graded coefficient ring are graded.** For
parameters homogeneous over the grading `𝓑` of `B`, the images of the total-degree pieces form
an internal direct sum of the cyclotomic quotient. -/
theorem isInternal_totalGradedPiece (hP : P.IsHomogeneousOver 𝓑) :
    DirectSum.IsInternal (totalGradedPiece P 𝓑 n Λ) := by
  have : Fact (P.IsHomogeneousOver 𝓑) := ⟨hP⟩
  refine TauCeti.DirectSum.isInternal_map_of_isHomogeneous_ker
    (QuiverHeckeAlgebra.totalGradedPiece P 𝓑 n) _ (mkAlgHom (P := P) (n := n) (Λ := Λ)).toRingHom
    mkAlgHom_surjective (fun _ _ => mem_totalGradedPiece_iff) ?_
  -- The kernel of the quotient map is the homogeneous cyclotomic ideal.
  convert isHomogeneous_cyclotomicIdeal_totalGradedPiece (P := P) (𝓑 := 𝓑) (n := n) (Λ := Λ)
  ext a
  simp

/-- For parameters homogeneous over `𝓑`, the total-degree pieces grade the cyclotomic quotient. -/
instance instGradedRingTotalGradedPiece [Fact (P.IsHomogeneousOver 𝓑)] :
    GradedRing (totalGradedPiece P 𝓑 n Λ) where
  __ := (isInternal_totalGradedPiece P 𝓑 n Λ Fact.out).chooseDecomposition

/-- **Cyclotomic quotients over a nonnegatively graded base are bounded below.** If every
coefficient of negative degree vanishes, then the total-degree pieces of the cyclotomic quotient
vanish in all sufficiently negative degrees. -/
theorem exists_forall_lt_totalGradedPiece_eq_bot [Fact (P.IsHomogeneousOver 𝓑)]
    (h𝓑 : ∀ a < 0, ∀ b ∈ 𝓑 a, b = 0) :
    ∃ d₀ : ℤ, ∀ d < d₀, totalGradedPiece P 𝓑 n Λ d = ⊥ := by
  obtain ⟨d₀, hd₀⟩ := TauCeti.GradedModule.exists_forall_lt_forall_mem_piece_eq_zero 𝓑
    (totalGradedPiece P 𝓑 n Λ) id h𝓑 fun a d b hb x hx => by
      simpa only [id, vadd_eq_add, add_comm d] using SetLike.GradedSMul.smul_mem hb hx
  exact ⟨d₀, fun d hd => (AddSubgroup.eq_bot_iff_forall _).mpr (hd₀ d hd)⟩

end Decomposition

end CyclotomicQuiverHeckeAlgebra

end TauCeti.KLR
