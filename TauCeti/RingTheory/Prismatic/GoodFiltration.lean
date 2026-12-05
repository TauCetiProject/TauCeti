/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.Prismatic.Nygaard

/-!
# Recognizing the Nygaard filtration

Let `φ` be a ring endomorphism and let `d` be a nonzerodivisor. Suppose that an ideal family `M`
satisfies `φ(Mⁱ) ⊆ dⁱ B`. Divided Frobenius then induces maps `Mⁱ / (Mⁱ ∩ Mⁱ⁺¹) → B / (d)`,
obtained from the graded divided Frobenius of the Nygaard filtration. The map in degree `i` is
injective exactly when `Mⁱ ∩ Fil_Nⁱ⁺¹ ⊆ Mⁱ⁺¹`, and a family with `M⁰ = B` is the Nygaard
filtration exactly when these maps are injective in every degree. No monotonicity, completeness
or separatedness assumption is needed.

The intended application is Bhatt–Scholze's proof of Proposition 12.8: once good filtrations are
formalized, identifying their graded pieces with conjugate pieces supplies this injectivity and
so shows that they are Nygaard.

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
`φ(Mⁱ) ⊆ dⁱ B`: the graded divided Frobenius `grDividedFrobenius` precomposed with the map to the
Nygaard graded piece. For a decreasing family the source is the graded piece `Mⁱ / Mⁱ⁺¹`. -/
noncomputable def grDividedFrobeniusOfLE (i : ℕ) :
    (M i ⧸ Submodule.comap (M i).subtype (M (i + 1))) →ₛₗ[φ] B ⧸ span {d} :=
  (grDividedFrobenius φ hd i).comp <|
    Submodule.mapQ _ _ (Submodule.inclusion (hM i)) fun x hx => by
      rw [Submodule.mem_comap] at hx
      exact hM (i + 1) hx

/-- On representatives, the graded map is divided Frobenius followed by reduction modulo `d`. -/
@[simp]
theorem grDividedFrobeniusOfLE_mk {i : ℕ} (x : M i) :
    grDividedFrobeniusOfLE φ hd M hM i (Submodule.Quotient.mk x) =
      Submodule.Quotient.mk (dividedFrobenius φ hd i ⟨x, hM i x.property⟩) :=
  grDividedFrobenius_mk φ hd (Submodule.inclusion (hM i) x)

/-- Injectivity in degree `i` means that `Mⁱ ∩ Fil_Nⁱ⁺¹ ⊆ Mⁱ⁺¹`. This is the one-step recognition
criterion. -/
theorem grDividedFrobeniusOfLE_injective_iff (i : ℕ) :
    Function.Injective (grDividedFrobeniusOfLE φ hd M hM i) ↔
      M i ⊓ fil φ (span {d}) (i + 1) ≤ M (i + 1) := by
  rw [grDividedFrobeniusOfLE, LinearMap.coe_comp,
    (grDividedFrobenius_injective φ hd i).of_comp_iff, ← LinearMap.ker_eq_bot,
    Submodule.ker_mapQ, ← le_bot_iff, Submodule.map_le_iff_le_comap, Submodule.comap_bot,
    Submodule.ker_mkQ]
  simp [IsMemLE.le_iff_mem_imp_mem, Submodule.mem_inf]

/-- A family of ideals starting at the whole ring and satisfying Frobenius divisibility is the
Nygaard filtration exactly when divided Frobenius is injective on each of its graded pieces. -/
theorem eq_fil_iff_grDividedFrobeniusOfLE_injective (hzero : M 0 = ⊤) :
    M = fil φ (span {d}) ↔
      ∀ i, Function.Injective (grDividedFrobeniusOfLE φ hd M hM i) := by
  simp_rw [grDividedFrobeniusOfLE_injective_iff]
  constructor
  · rintro rfl i
    exact inf_le_right
  · intro hinj
    funext i
    induction i with
    | zero => simp [hzero]
    | succ i ih =>
      refine le_antisymm (hM (i + 1)) ?_
      simpa [ih, inf_eq_right.2 (fil_antitone (φ := φ) (J := span {d}) i.le_succ)] using hinj i

end TauCeti.Prismatic.Nygaard
