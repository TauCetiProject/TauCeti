/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.Prismatic.Nygaard

/-!
# Recognizing the Nygaard filtration

Let `φ` be a ring endomorphism and let `d` be a nonzerodivisor. Suppose that a decreasing
ideal filtration `M` satisfies `φ(Mⁱ) ⊆ dⁱ B`. Divided Frobenius then induces
maps `Mⁱ / Mⁱ⁺¹ → B / (d)`. If these maps are injective in every degree, `M` is the Nygaard
filtration. In particular, proving that these maps identify the graded pieces with a
conjugate filtration recognizes a good filtration. No completeness or separatedness assumption
is needed.

The key point is that the kernel in degree `i` consists of classes represented by
`Mⁱ ∩ Fil_Nⁱ⁺¹`. Injectivity therefore identifies successive terms, and induction starting
with `M⁰ = B` identifies the entire filtration.

## References

* B. Bhatt and P. Scholze, *Prisms and prismatic cohomology*, Ann. of Math. 196 (2022),
  proof of Proposition 12.8.
-/

public section

namespace TauCeti.Prismatic.Nygaard

open Ideal

variable {B : Type*} [CommRing B] (φ : B →+* B) {d : B} (hd : IsRegular d)
    (M : ℕ → Ideal B) (hM : ∀ i, M i ≤ fil φ (span {d}) i)

/-- Divided Frobenius modulo `d` on `Mⁱ / (Mⁱ ∩ Mⁱ⁺¹)` for an ideal family satisfying
`φ(Mⁱ) ⊆ dⁱ B`. For a decreasing family this is the graded piece `Mⁱ / Mⁱ⁺¹`. -/
noncomputable def grDividedFrobeniusOfLE (i : ℕ) :
    (M i ⧸ Submodule.comap (M i).subtype (M (i + 1))) →ₛₗ[φ]
      B ⧸ span {d} :=
  Submodule.liftQ _
    (((span {d}).mkQ.comp (dividedFrobenius φ hd i)).comp
      (Submodule.inclusion (hM i))) fun x hx => by
    rw [LinearMap.mem_ker, LinearMap.comp_apply, LinearMap.comp_apply,
      Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero]
    exact (dividedFrobenius_mem_span_singleton_iff hd _).2 (hM (i + 1) hx)

/-- On representatives, the graded map is divided Frobenius followed by reduction modulo `d`. -/
@[simp]
theorem grDividedFrobeniusOfLE_mk {i : ℕ} (x : M i) :
    grDividedFrobeniusOfLE φ hd M hM i (Submodule.Quotient.mk x) =
      Submodule.Quotient.mk (dividedFrobenius φ hd i ⟨x, hM i x.property⟩) :=
  (rfl)

/-- Injectivity in degree `i` means that `Mⁱ⁺¹` is the intersection of `Mⁱ` with the next
Nygaard step. This is the one-step recognition criterion. -/
theorem grDividedFrobeniusOfLE_injective_iff (hmono : Antitone M) (i : ℕ) :
    Function.Injective (grDividedFrobeniusOfLE φ hd M hM i) ↔
      M (i + 1) = M i ⊓ fil φ (span {d}) (i + 1) := by
  rw [injective_iff_map_eq_zero]
  constructor
  · intro h
    apply le_antisymm
    · exact le_inf (hmono i.le_succ) (hM (i + 1))
    · intro x hx
      have hz := h (Submodule.Quotient.mk (⟨x, hx.1⟩ : M i)) (by
        rw [grDividedFrobeniusOfLE_mk, Submodule.Quotient.mk_eq_zero,
          dividedFrobenius_mem_span_singleton_iff]
        exact hx.2)
      exact (Submodule.Quotient.mk_eq_zero
        (Submodule.comap (M i).subtype (M (i + 1)))).1 hz
  · intro h x hx
    induction x using Submodule.Quotient.induction_on with
    | H x =>
      rw [grDividedFrobeniusOfLE_mk, Submodule.Quotient.mk_eq_zero,
        dividedFrobenius_mem_span_singleton_iff] at hx
      apply (Submodule.Quotient.mk_eq_zero _).2
      exact h ▸ ⟨x.property, hx⟩

/-- A filtration starting at the whole ring and satisfying Frobenius divisibility is Nygaard
exactly when divided Frobenius is injective on each graded piece. In particular a good
filtration is Nygaard: its graded identifications with conjugate pieces supply injectivity. -/
theorem eq_fil_iff_grDividedFrobeniusOfLE_injective (hzero : M 0 = ⊤)
    (hmono : Antitone M) :
    M = fil φ (span {d}) ↔
      ∀ i, Function.Injective (grDividedFrobeniusOfLE φ hd M hM i) := by
  constructor
  · intro h i
    rw [grDividedFrobeniusOfLE_injective_iff φ hd M hM hmono]
    subst M
    exact (inf_eq_right.2 (fil_antitone (φ := φ) (J := span {d}) i.le_succ)).symm
  · intro hinj
    funext i
    induction i with
    | zero => simp [hzero]
    | succ i ih =>
      rw [(grDividedFrobeniusOfLE_injective_iff φ hd M hM hmono i).1 (hinj i), ih]
      exact inf_eq_right.2 (fil_antitone (φ := φ) (J := span {d}) i.le_succ)

end TauCeti.Prismatic.Nygaard
