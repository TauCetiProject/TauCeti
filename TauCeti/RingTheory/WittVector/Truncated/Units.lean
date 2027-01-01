/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.WittVector.Truncated.Basic

import TauCeti.RingTheory.WittVector.Truncated.Teichmuller
import TauCeti.RingTheory.WittVector.Truncated.Verschiebung

/-!
# Units in finite Witt rings via ghost components

Over any commutative ring `R`, a finite Witt vector `x : W_n(R)` is a unit if and only if all of
its ghost components are units (`TruncatedWittVector.isUnit_iff_forall_isUnit_ghostComponent`). In
particular, an integer invertible in `R` is invertible in every `W_n(R)`, and conversely when `n`
is positive, so `W_n(R)` is a `ℤ_(p)`-algebra whenever `R` is one.

If a ring homomorphism `f : A →+* B` reflects units, then so does `W_n(f) : W_n(A) →+* W_n(B)`
(`TruncatedWittVector.isLocalHom_map`). So if the first `h` coordinates of a unit `x` of `W(B)` come
from `A`, then so do those of `x⁻¹` (`WittVector.coeff_mem_range_of_mul_eq_one`).

## References

* B. Bhatt and P. Scholze, *Prisms and prismatic cohomology*, Lemma 2.15 (length-two case).
* Langer and Zink, *De Rham–Witt cohomology for a proper and smooth morphism*, §1.1.
-/

public section

namespace TruncatedWittVector

variable {p : ℕ} [Fact p.Prime] {R : Type*} [CommRing R]

/-- Over any commutative ring, a finite Witt vector is a unit if and only if every ghost component
is a unit. -/
theorem isUnit_iff_forall_isUnit_ghostComponent {n : ℕ} (x : TruncatedWittVector p n R) :
    IsUnit x ↔ ∀ i, IsUnit (ghostComponent i x) := by
  refine ⟨fun hx i ↦ hx.map (ghostComponent i), fun hx ↦ ?_⟩
  induction n with
  | zero =>
    have : Subsingleton (TruncatedWittVector p 0 R) := ⟨fun _ _ ↦ ext fun i ↦ i.elim0⟩
    exact isUnit_of_subsingleton x
  | succ n ih =>
    obtain ⟨u, hu⟩ := (hx 0).exists_right_inv
    -- The error `1 - x [u]` has zeroth coordinate `0`, so it is a Verschiebung `V w`.
    have hker : 1 - x * teichmuller p (n + 1) u ∈
        (RingHom.ker (truncate (p := p) (R := R) (Nat.le_add_left 1 n)) :
          Set (TruncatedWittVector p (n + 1) R)) := by
      rw [SetLike.mem_coe, RingHom.mem_ker]
      ext i
      rw [Subsingleton.elim i 0, ← ghostComponent_zero, ← ghostComponent_zero]
      rw [ghostComponent_zero] at hu
      simp [hu]
    rw [ker_truncate_eq_range_iterateVerschiebung] at hker
    obtain ⟨w, hw⟩ := hker
    simp only [iterateVerschiebung_succ, iterateVerschiebung_zero, AddMonoidHom.comp_apply,
      AddMonoidHom.id_apply, Nat.add_zero] at hw
    -- The ghost components of `F x` are the remaining ghost components of `x`, so `F x` is a unit.
    have hF : IsUnit (frobenius n x) :=
      ih (frobenius n x) fun i ↦ by simpa only [ghostComponent_frobenius] using hx i.succ
    obtain ⟨v, hv⟩ := hF.exists_right_inv
    refine IsUnit.of_mul_eq_one (teichmuller p (n + 1) u + verschiebung n (w * v)) ?_
    rw [mul_add, mul_comm x (verschiebung n _), ← verschiebung_mul_frobenius, mul_assoc,
      mul_comm v, hv, mul_one, hw]
    ring

/-- A natural number invertible in `R` is invertible in the finite Witt ring `W_n(R)`. -/
theorem isUnit_natCast {m : ℕ} (hm : IsUnit (m : R)) (n : ℕ) :
    IsUnit (m : TruncatedWittVector p n R) :=
  (isUnit_iff_forall_isUnit_ghostComponent _).mpr fun _ ↦ by simpa only [map_natCast] using hm

/-- A natural number is invertible in a finite Witt ring of positive length exactly when it is
invertible in the coefficient ring. -/
@[simp]
theorem isUnit_natCast_iff {m n : ℕ} :
    IsUnit (m : TruncatedWittVector p (n + 1) R) ↔ IsUnit (m : R) :=
  ⟨fun h ↦ by simpa using h.map (ghostComponent (p := p) (R := R) (0 : Fin (n + 1))),
    fun h ↦ isUnit_natCast h _⟩

/-- If `f : A →+* B` reflects units, then so does the induced map `W_n(A) →+* W_n(B)`. -/
instance isLocalHom_map {A B : Type*} [CommRing A] [CommRing B] (n : ℕ) (f : A →+* B)
    [IsLocalHom f] : IsLocalHom (map (p := p) n f) where
  map_nonunit x hx := (isUnit_iff_forall_isUnit_ghostComponent x).2 fun i ↦
    isUnit_of_map_unit f _ <| by
      simpa using (isUnit_iff_forall_isUnit_ghostComponent _).1 hx i

end TruncatedWittVector

/-- Let `f : A →+* B` reflect units. If the first `h` Witt coordinates of a unit `x` of `W(B)` come
from `A`, then so do the first `h` Witt coordinates of its inverse. -/
theorem WittVector.coeff_mem_range_of_mul_eq_one {p : ℕ} [Fact p.Prime] {A B : Type*} [CommRing A]
    [CommRing B] (f : A →+* B) [IsLocalHom f] {h : ℕ} {x y : WittVector p B} (hxy : x * y = 1)
    (hx : ∀ m < h, x.coeff m ∈ f.range) {m : ℕ} (hm : m < h) : y.coeff m ∈ f.range := by
  obtain ⟨v, hv⟩ : truncate h x ∈ (TruncatedWittVector.map h f).range :=
    (TruncatedWittVector.mem_range_map_iff _).2 fun i ↦ by simpa using hx i i.isLt
  have hxy' : truncate h x * truncate h y = 1 := by rw [← map_mul, hxy, map_one]
  have hxu := IsUnit.of_mul_eq_one _ hxy'
  obtain ⟨w, hw⟩ := (isUnit_of_map_unit (TruncatedWittVector.map h f) v (hv ▸ hxu)).exists_right_inv
  have hy : TruncatedWittVector.map h f w = truncate h y :=
    hxu.mul_left_cancel (by rw [hxy', ← hv, ← map_mul, hw, map_one])
  simpa using (TruncatedWittVector.mem_range_map_iff f).1 ⟨w, hy⟩ ⟨m, hm⟩
