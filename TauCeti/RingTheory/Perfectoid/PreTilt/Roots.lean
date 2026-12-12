/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.Perfectoid.PreTilt.Map

/-!
# Compatible roots in the kernel of a ring homomorphism

Let `f : A →+* B` be a map from a `p`-adically complete ring to a `p`-adically separated ring.
The sharp map carries the kernel of the tilted map onto the elements of `ker f` admitting
compatible `p`-power roots in `ker f`. This lets one impose the vanishing of a whole sequence
of roots by imposing a single equation on the tilt.
-/

public section

namespace PreTilt

variable {A B : Type*} [CommRing A] [CommRing B] (p : ℕ) [Fact p.Prime]
  [Fact ¬IsUnit (p : A)] [Fact ¬IsUnit (p : B)] [IsAdicComplete (Ideal.span {(p : A)}) A]
  [IsHausdorff (Ideal.span {(p : B)}) B]

/-- An element of `A` is the sharp of an element killed by the tilt of `f` if and only if
it admits a compatible system of `p`-power roots all killed by `f`. -/
theorem exists_untilt_eq_and_map_eq_zero_iff (f : A →+* B) (a : A) :
    (∃ x : PreTilt A p, x.untilt = a ∧ map p f x = 0) ↔
      ∃ r : ℕ → A, r 0 = a ∧ (∀ n, r (n + 1) ^ p = r n) ∧ ∀ n, f (r n) = 0 := by
  constructor
  · rintro ⟨x, rfl, hx⟩
    refine ⟨fun n ↦ (((frobeniusEquiv (PreTilt A p) p).symm^[n]) x).untilt, rfl,
      untilt_iterate_frobeniusEquiv_symm_succ_pow x, fun n ↦ ?_⟩
    refine (apply_untilt_eq_of_map_eq (g := f) (v := 0) ?_).trans (by rw [untilt_zero, map_zero])
    rw [RingHom.map_iterate_frobeniusEquiv_symm, hx, iterate_map_zero, map_zero]
  · rintro ⟨r, rfl, hr, h⟩
    refine ⟨ofRoots r hr, untilt_ofRoots r hr, ext fun n ↦ ?_⟩
    simp [h]

end PreTilt
