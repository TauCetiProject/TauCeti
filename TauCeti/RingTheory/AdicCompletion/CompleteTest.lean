/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.AdicCompletion.Bijective

/-!
# Testing equivalences on adic completions by maps to complete modules

For a finitely generated ideal the complete modules detect which linear
maps become bijective upon completion. In fact two tests suffice, one
for the completion of the source and one for that of the target.
-/

public noncomputable section

namespace AdicCompletion

universe u v

variable {R : Type u} [CommRing R] {I : Ideal R} (hI : I.FG)
  {M N : Type*} [AddCommGroup M] [Module R M] [AddCommGroup N] [Module R N]
  (f : M →ₗ[R] N)

include hI in
/-- Lifting the unit on the source and uniqueness on the target suffice
to detect bijectivity on completions. -/
theorem map_bijective_of_complete_tests
    (hs : ∃ u : N →ₗ[R] AdicCompletion I M, u ∘ₗ f = of I M)
    (ht : Function.Injective fun g : N →ₗ[R] AdicCompletion I N ↦ g ∘ₗ f) :
    Function.Bijective (map I f) := by
  let := isAdicComplete (M := M) hI
  let := isAdicComplete (M := N) hI
  obtain ⟨u, hu⟩ := hs
  obtain ⟨v, hv⟩ := (bijective_comp_of_map_bijective (bijective_map_of (M := N) hI)
    (P := AdicCompletion I M)).2 u
  have hv' (x : N) : v (of I N x) = u x := LinearMap.congr_fun hv x
  have hu' (x : M) : u (f x) = of I M x := LinearMap.congr_fun hu x
  let F := (map I f).restrictScalars R
  have hF (x : M) : F (of I M x) = of I N (f x) := map_of I f x
  have h₁ : v ∘ₗ F = LinearMap.id := by
    apply (bijective_comp_of_map_bijective (bijective_map_of (M := M) hI)).1
    apply LinearMap.ext
    intro x
    change v (F (of I M x)) = of I M x
    rw [hF, hv', hu']
  have h₂ : F ∘ₗ v = LinearMap.id := by
    apply (bijective_comp_of_map_bijective (bijective_map_of (M := N) hI)).1
    apply ht
    apply LinearMap.ext
    intro x
    change F (v (of I N (f x))) = of I N (f x)
    rw [hv', hu', hF]
  exact ⟨Function.LeftInverse.injective (f := F) (g := v) (fun x ↦ LinearMap.congr_fun h₁ x),
    Function.RightInverse.surjective (f := F) (g := v) (fun x ↦ LinearMap.congr_fun h₂ x)⟩

include hI in
/-- A map is an equivalence on completion exactly when all complete modules
see a bijection by precomposition. -/
theorem map_bijective_iff_forall_complete {X Y : Type v}
    [AddCommGroup X] [Module R X] [AddCommGroup Y] [Module R Y] (g : X →ₗ[R] Y) :
    Function.Bijective (map I g) ↔
      ∀ (Z : Type v) [AddCommGroup Z] [Module R Z] [IsAdicComplete I Z],
        Function.Bijective (fun t : Y →ₗ[R] Z ↦ t ∘ₗ g) := by
  refine ⟨fun h _ _ _ _ ↦ bijective_comp_of_map_bijective h, fun h ↦ ?_⟩
  let := isAdicComplete (M := X) hI
  let := isAdicComplete (M := Y) hI
  exact map_bijective_of_complete_tests hI g
    ((h (AdicCompletion I X)).2 (of I X)) (h (AdicCompletion I Y)).1

end AdicCompletion
