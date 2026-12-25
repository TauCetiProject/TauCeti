/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.Ideal.Quotient.Nilpotent

/-!
# Nilpotence in ring quotients

For a positive power of a two-sided ideal, nilpotence in the quotient is equivalent to
nilpotence modulo the original ideal. The zeroth-power quotient is the zero ring. In particular,
the class of any element of `I` has vanishing `n`-th power modulo `I ^ n`.
This allows a representation kernel to be refined by taking powers without losing nilpotence of
its operators.
The ring need not be commutative.

For commutative rings, the quotient by the nilradical is reduced, and the image of an ideal `I`
in `R ⧸ I ^ n` consists of nilpotent elements. Likewise, a map `τ : R → B` induces a map with
nilpotent kernel on the quotient by any ideal between `(ker τ) ^ n` and `ker τ`.
For a ring homomorphism `f`, the preimage of `I` under `f` is nilpotent modulo the
preimage of `I ^ n` (`Ideal.isNilpotent_map_mk_comap_pow`).
-/

public section

namespace TauCeti

/-- The quotient of a commutative ring by its nilradical is reduced. -/
instance isReduced_quotient_nilradical (A : Type*) [CommRing A] :
    IsReduced (A ⧸ nilradical A) := by
  rw [← Ideal.isRadical_iff_quotient_reduced, nilradical]
  exact Ideal.radical_isRadical ⊥

variable {A : Type*} [Ring A]

/-- The `n`-th power of the class of an element of `I` vanishes modulo `I ^ n`. -/
theorem _root_.Ideal.Quotient.mk_pow_eq_zero_of_mem {I : Ideal A} [I.IsTwoSided] {a : A}
    (ha : a ∈ I) (n : ℕ) : (Ideal.Quotient.mk (I ^ n) a) ^ n = 0 := by
  rw [← map_pow, Ideal.Quotient.eq_zero_iff_mem]
  exact Ideal.pow_mem_pow ha n

/-- Nilpotence modulo a power of a two-sided ideal is equivalent to nilpotence modulo the ideal,
except that the zeroth-power quotient is the zero ring. -/
@[simp]
theorem _root_.Ideal.isNilpotent_quotient_pow_iff
    (I : Ideal A) [I.IsTwoSided] (n : ℕ) {a : A} :
    IsNilpotent (Ideal.Quotient.mk (I ^ n) a) ↔
      n = 0 ∨ IsNilpotent (Ideal.Quotient.mk I a) := by
  constructor
  · intro ha
    by_cases hn : n = 0
    · exact Or.inl hn
    · right
      simpa only [Ideal.Quotient.factor_mk] using
        ha.map (Ideal.Quotient.factor (Ideal.pow_le_self hn))
  · rintro (rfl | ha)
    · refine ⟨1, ?_⟩
      rw [← map_pow, Ideal.Quotient.eq_zero_iff_mem]
      simp [Submodule.pow_zero]
    · obtain ⟨e, he⟩ := ha
      rw [← map_pow, Ideal.Quotient.eq_zero_iff_mem] at he
      refine ⟨e * n, ?_⟩
      rw [← map_pow, Ideal.Quotient.eq_zero_iff_mem, pow_mul]
      exact Ideal.pow_mem_pow he n

/-- An element of a two-sided ideal `I` is nilpotent modulo every power of `I`. -/
theorem _root_.Ideal.Quotient.isNilpotent_mk_pow_of_mem {I : Ideal A} [I.IsTwoSided] {a : A}
    (ha : a ∈ I) (n : ℕ) : IsNilpotent (Ideal.Quotient.mk (I ^ n) a) :=
  ⟨n, Ideal.Quotient.mk_pow_eq_zero_of_mem ha n⟩

section CommRing

variable {R : Type*} [CommRing R]

/-- The image of an ideal `I` in `R ⧸ I ^ n` consists of nilpotent elements. -/
theorem _root_.Ideal.map_mk_pow_le_nilradical (I : Ideal R) (n : ℕ) :
    I.map (Ideal.Quotient.mk (I ^ n)) ≤ nilradical (R ⧸ I ^ n) :=
  Ideal.map_le_iff_le_comap.2 fun _ ha ↦
    mem_nilradical.2 (Ideal.Quotient.isNilpotent_mk_pow_of_mem ha n)

/-- Let `I` be an ideal between `(ker τ) ^ n` and `ker τ`. The map `R ⧸ I → B` induced by `τ` has a
nilpotent kernel, with `n`-th power zero. -/
theorem _root_.Ideal.ker_liftₐ_pow_eq_bot {O B : Type*} [CommSemiring O] [Algebra O R] [Semiring B]
    [Algebra O B] {τ : R →ₐ[O] B} {I : Ideal R} (h : ∀ a ∈ I, τ a = 0) {n : ℕ}
    (hn : RingHom.ker (τ : R →+* B) ^ n ≤ I) :
    RingHom.ker (Ideal.Quotient.liftₐ I τ h : R ⧸ I →+* B) ^ n = ⊥ := by
  have : (Ideal.Quotient.liftₐ I τ h : R ⧸ I →+* B) = Ideal.Quotient.lift I (τ : R →+* B) h :=
    RingHom.ext fun _ ↦ Ideal.Quotient.liftₐ_apply ..
  rw [this, Ideal.ker_quotient_lift (τ : R →+* B) h, ← Ideal.map_pow, Ideal.map_mk_eq_bot_of_le hn]

/-- For a ring homomorphism `f : R →+* S` and an ideal `I` of `S`, the preimage of `I` becomes a
nilpotent ideal modulo the preimage of `I ^ n`. -/
theorem _root_.Ideal.isNilpotent_map_mk_comap_pow {S : Type*} [CommSemiring S] (f : R →+* S)
    (I : Ideal S) (n : ℕ) :
    IsNilpotent ((I.comap f).map (Ideal.Quotient.mk ((I ^ n).comap f))) := by
  refine ⟨n, ?_⟩
  rw [← Ideal.map_pow, Ideal.zero_eq_bot, Ideal.map_eq_bot_iff_le_ker, Ideal.mk_ker]
  exact Ideal.le_comap_pow f n

end CommRing

end TauCeti

/-- The kernel of the map induced modulo a power of its kernel has that power zero. -/
theorem Ideal.Quotient.ker_liftₐ_pow_eq_bot {S C D : Type*} [CommRing S] [CommRing C] [CommRing D]
    [Algebra S C] [Algebra S D] (ε : C →ₐ[S] D) (n : ℕ)
    (h : RingHom.ker ε.toRingHom ^ (n + 1) ≤ RingHom.ker ε.toRingHom) :
    RingHom.ker (Ideal.Quotient.liftₐ _ ε h).toRingHom ^ (n + 1) = ⊥ := by
  have he : (Ideal.Quotient.liftₐ _ ε h).toRingHom =
      Ideal.Quotient.lift _ ε.toRingHom h := by
    ext x
    exact Ideal.Quotient.liftₐ_apply _ ε h x
  rw [he, Ideal.ker_quotient_lift, ← Ideal.map_pow]
  exact Ideal.map_mk_eq_bot_of_le le_rfl
