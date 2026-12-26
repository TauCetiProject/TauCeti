/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.Prismatic.QDividedFrobenius
public import TauCeti.RingTheory.Prismatic.NygaardBasis
public import TauCeti.RingTheory.AdicCompletion.TopologicalBasis.Completion
public import TauCeti.RingTheory.AdicCompletion.TopologicalBasis.Quotient
import TauCeti.RingTheory.Prismatic.QDividedIndecomposable

/-!
# Nygaard steps and graded images in the q-divided algebra

We compute the Frobenius preimages and the images of graded divided Frobenius of the
algebraic model in Bhatt and Scholze, *Prisms and prismatic cohomology*, Lemma 12.7.
The weight-zero coefficients of the first step are divisible by the *inverse* Frobenius
of the prism generator. This distinction matters when detecting indecomposables.
-/

public section

namespace TauCeti.Prismatic.QDividedAlgebra

open QCrys Nygaard Ideal

variable {A K ι : Type*} [CommRing A] [Field K] [Algebra A K] [FaithfulSMul A K]
  [AddCommMonoid ι] {q : A} {w : ι → ℕ} {p : ℕ} {φ : A ≃+* A} {f : K →+* K} {σ : ι ≃+ ι}
  (hf : ∀ a, f (algebraMap A K a) = algebraMap A K (φ a))
  (hn : ∀ i, qFactorial q (w i) ≠ 0) (hq : φ q = q ^ p)
  (hu : ∀ k : ℕ, ¬p ∣ k → IsUnit (qInteger q k))
  (hs : ∀ i, w (σ i) / p = w i) (hw : ∀ i j, w i + w j ≤ w (i + j))
  (hd : IsLeftRegular (qInteger q p))

local notation "B" => (algebra K q w)
local notation "d" => qInteger q p
local notation "D" => algebraMap A B d
local notation "Φ" => frobenius (φ := φ.toRingHom) (σ := σ.toAddMonoidHom)
  hf (fun i ↦ hn (σ i)) hq hu hs
local notation "b" => basis K hw hn

include hd in
private theorem division_bot (k : ℕ) :
    ∃ l : ℕ, ∀ a, d * a ∈ (⊥ : Ideal A) ^ l → a ∈ (⊥ : Ideal A) ^ k := by
  refine ⟨1, fun a ha ↦ ?_⟩
  rw [pow_one, Ideal.mem_bot] at ha
  rw [show a = 0 from hd (ha.trans (mul_zero _).symm)]
  exact zero_mem _

private theorem frobenius_basis (i : ι) :
    ∃ u : Aˣ, Φ (((b).toAdicBasis ⊥).b i) =
      ((u : A) * d ^ w i) • ((b).toAdicBasis ⊥).b (σ i) := by
  simp only [Module.Basis.toAdicBasis_b, basis_apply]
  exact frobenius_generator _ _ _ _ _ i

include hd in
/-- The coefficient criterion for the Nygaard filtration before completion. -/
theorem mem_fil_iff {x : B} {n : ℕ} :
    x ∈ fil Φ (span {D}) n ↔ ∀ i, φ.symm d ^ (n - w i) ∣ (b).repr x i := by
  simpa only [Module.Basis.toAdicBasis_coord, Module.Basis.coord_apply] using
    Nygaard.mem_fil_iff_forall_coord ((b).toAdicBasis ⊥) (φ := φ) (σ := σ.toEquiv)
      (frobenius_algebraMap _ _ _ _ _) (division_bot hd)
      (frobenius_basis hf hn hq hu hs hw) (φ.apply_symm_apply d) (x := x) (n := n)

/-- The graded image consists exactly of the classes supported in weights below
`p * (n + 1)` after reduction modulo the prism generator. -/
theorem mk_mem_range_grDividedFrobenius_iff (hp : 0 < p) (hD : IsRegular D)
    {y : B} {n : ℕ} :
    Ideal.Quotient.mk _ y ∈ Set.range (grDividedFrobenius Φ hD n) ↔
      ∀ i, p * (n + 1) ≤ w i → d ∣ (b).repr y i := by
  have hd : IsLeftRegular d := by
    have hr := (isSMulRegular_algebraMap_iff B).mp hD.left.isSMulRegular
    intro x y h
    change d * x = d * y at h
    have he : x • (b) 0 = y • (b) 0 := by
      apply hr
      change d • x • (b) 0 = d • y • (b) 0
      rw [← mul_smul, ← mul_smul, h]
    simpa only [map_smul, Module.Basis.coord_apply, Module.Basis.repr_self,
      Finsupp.single_eq_same, smul_eq_mul, mul_one] using congrArg ((b).coord 0) he
  rw [Nygaard.mk_mem_range_grDividedFrobenius_iff_forall_coord ((b).toAdicBasis ⊥)
    (φ := φ) (σ := σ.toEquiv) (frobenius_algebraMap _ _ _ _ _) (division_bot hd)
    (frobenius_basis hf hn hq hu hs hw) (r := 1) (by simp)]
  conv_rhs => rw [σ.surjective.forall]
  refine forall_congr' fun i ↦ ?_
  rw [mul_comm p, ← Nat.le_div_iff_mul_le hp, hs, Module.Basis.toAdicBasis_coord,
    Module.Basis.coord_apply]
  exact Iff.rfl

/-- Each basis element belongs to the Nygaard step indexed by its weight. -/
theorem generator_mem_fil (i : ι) : generator K q w i ∈ fil Φ (span {D}) (w i) := by
  obtain ⟨u, he⟩ := frobenius_generator (φ := φ.toRingHom) (σ := σ.toAddMonoidHom)
    hf (fun j ↦ hn (σ j)) hq hu hs i
  rw [mem_fil_span_singleton_iff, he, Algebra.smul_def, map_mul, map_pow]
  exact dvd_mul_of_dvd_left (dvd_mul_left _ _) _

include hd hw in
/-- The normalized monomial of weight `p` lies outside the square of the first
Nygaard step if the two prism generators lie in a common proper ideal. -/
theorem generator_notMem_fil_one_sq {k : ι} (hk : w k = p)
    (hproper : span {d, φ.symm d} ≠ ⊤) :
    generator K q w k ∉ fil Φ (span {D}) 1 ^ 2 := by
  refine generator_notMem_sq K hw hn (fun n h ↦
    isUnit_qFactorial_of_div_eq_zero hu (Nat.div_eq_of_lt h))
    (subset_span (by simp)) hproper ?_ hk
  intro x hx i hi
  have hc := (mem_fil_iff hf hn hq hu hs hw hd).mp hx i
  rw [hi, Nat.sub_zero, pow_one] at hc
  exact (span_singleton_le_iff_mem _ |>.mpr (show φ.symm d ∈ span {d, φ.symm d} from
    subset_span (by simp))) (mem_span_singleton.mpr hc)

include hw in
/-- The image of the graded divided Frobenius is precisely the span of all the
normalized monomials whose weight is below the cutoff, in the reduction. -/
theorem range_grDividedFrobenius_eq_span (hp : 0 < p) (hD : IsRegular D) (n : ℕ) :
    Set.range (grDividedFrobenius Φ hD n) =
      (↑(Submodule.span A ((fun i ↦ Ideal.Quotient.mk (span {D}) (generator K q w i)) ''
        {i | w i < p * (n + 1)})) : Set (B ⧸ span {D})) := by
  ext y
  obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective y
  rw [mk_mem_range_grDividedFrobenius_iff hf hn hq hu hs hw hp hD, SetLike.mem_coe]
  have h := ((b).toAdicBasis ⊥).mk_mem_closedSpan_iff («d» := d)
    {i | w i < p * (n + 1)} x
  simp only [Module.Basis.toAdicBasis_b, basis_apply, Set.mem_ofPred_eq, not_lt,
    Module.Basis.toAdicBasis_coord, Module.Basis.coord_apply] at h
  exact h.symm.trans ⟨fun h ↦ by simpa using h 1, fun hx _ ↦ Submodule.mem_sup_left hx⟩

end TauCeti.Prismatic.QDividedAlgebra
