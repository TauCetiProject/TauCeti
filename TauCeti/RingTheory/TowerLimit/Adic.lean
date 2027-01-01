/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.AdicCompletion.Basic
public import Mathlib.RingTheory.Finiteness.Ideal
public import TauCeti.RingTheory.TowerLimit
import Mathlib.CategoryTheory.Functor.OfSequence
import TauCeti.Algebra.Category.ModuleCat.Tower.Completion
import TauCeti.RingTheory.AdicCompletion.Basic
import TauCeti.RingTheory.AdicCompletion.Finite
import TauCeti.RingTheory.AdicCompletion.Nilpotent

/-!
# The limit of an adic tower of rings

Let `R` be the limit of a tower `A₀ ← A₁ ← ⋯` of commutative rings, let `J` be the kernel of
`R → A₀` and let `Jₙ` be the image of `J` in `Aₙ`. The tower is called *adic* here if all
transitions are surjective (`hτ`), the kernel of `Aₙ₊₁ → Aₙ` is `Jₙ₊₁ ^ (n + 1)` for `n ≥ 1`
(`hker`) and the kernel of `A₁ → A₀` is finitely generated (`hfg`). No ring is assumed
Noetherian.

## Main results

Under the hypotheses above:

* `TauCeti.IsRingTowerLimit.ker_π_eq_pow`: the kernel of `R → Aₙ` is `J ^ (n + 1)`.
* `TauCeti.IsRingTowerLimit.fg_ker_π_zero`: `J` is finitely generated.
* `TauCeti.IsRingTowerLimit.isAdicComplete_ker_π_zero`: `R` is `J`-adically complete.

## References

* Grothendieck–Dieudonné, *EGA I*, Ch. 0, 7.2.7–7.2.8 and Ch. I, 10.6.3.
-/

public section

namespace TauCeti.IsRingTowerLimit

open CategoryTheory Opposite

universe u v

variable {A : ℕ → Type v} [∀ n, CommRing (A n)] {τ : ∀ n, A (n + 1) →+* A n}
  {R : Type u} [CommRing R] {π : ∀ n, R →+* A n} (h : IsRingTowerLimit τ π)

/-- The tower `n ↦ Aₙ` as a tower of `R`-modules. -/
private noncomputable def moduleTower : ModuleTower.{v} R :=
  let (n : ℕ) : Algebra R (A n) := (π n).toAlgebra
  Functor.ofOpSequence (X := fun n ↦ ModuleCat.of R (A n)) fun n ↦
    ModuleCat.ofHom ({ τ n with commutes' := h.τ_π n } : A (n + 1) →ₐ[R] A n).toLinearMap

/-- The transitions of `moduleTower` are the transitions of the tower of rings. -/
private theorem moduleTower_transition (n : ℕ) (x : A (n + 1)) :
    (moduleTower h).transition n x = (τ n x : A n) := by
  rw [ModuleTower.transition_def]
  delta moduleTower
  rw [Functor.ofOpSequence_map_homOfLE_succ]
  -- The morphism of `moduleTower` is `τ n`, bundled first as an algebra map and then as linear.
  rfl

/-- The projections of the limit ring, assembled into a map to the limit of `moduleTower`. -/
private noncomputable def limHom : R →ₗ[R] (moduleTower h).lim :=
  let (n : ℕ) : Algebra R (A n) := (π n).toAlgebra
  (moduleTower h).limLift (fun n ↦ Algebra.linearMap R (A n)) fun n ↦
    LinearMap.ext fun r ↦ (moduleTower_transition h n _).trans (h.τ_π n r)

/-- The coordinates of `limHom` are the projections of the limit ring. -/
private theorem limπ_limHom (n : ℕ) (r : R) :
    (moduleTower h).limπ n (limHom h r) = (π n r : A n) := by
  let (n : ℕ) : Algebra R (A n) := (π n).toAlgebra
  rw [ModuleTower.limπ_apply]
  exact ModuleTower.coe_limLift_apply _ _ _ r n

/-- The limit ring is the limit of `moduleTower`. -/
private noncomputable def limEquiv : R ≃ₗ[R] (moduleTower h).lim :=
  LinearEquiv.ofBijective (limHom h) <| by
    refine ⟨fun r s hrs ↦ h.ext fun n ↦
      (limπ_limHom h n r).symm.trans (hrs ▸ limπ_limHom h n s), fun x ↦ ?_⟩
    let y (n : ℕ) : A n := (moduleTower h).limπ n x
    have hy (n : ℕ) : τ n (y (n + 1)) = y n := by
      rw [← moduleTower_transition h]
      exact LinearMap.congr_fun ((moduleTower h).transition_comp_limπ n) x
    exact ⟨h.lift y hy,
      (moduleTower h).lim_ext fun n ↦ (limπ_limHom h n _).trans (h.π_lift y hy n)⟩

/-- The coordinates of `limEquiv` are the projections of the limit ring. -/
private theorem limπ_limEquiv (n : ℕ) (r : R) :
    (moduleTower h).limπ n (limEquiv h r) = (π n r : A n) := by
  -- `limEquiv h` is `limHom h` as a function.
  exact limπ_limHom h n r

include h

/-- The image of `J` at level one is the kernel of `A₁ → A₀`. -/
private theorem map_ker_π_zero_one (hτ : ∀ n, Function.Surjective (τ n)) :
    (RingHom.ker (π 0)).map (π 1) = RingHom.ker (τ 0) := by
  rw [← h.comp_eq 0, ← RingHom.comap_ker,
    Ideal.map_comap_of_surjective _ (h.π_surjective hτ 1)]

variable (hτ : ∀ n, Function.Surjective (τ n))
  (hker : ∀ n, RingHom.ker (τ (n + 1)) =
    (Ideal.map (π (n + 2)) (RingHom.ker (π 0))) ^ (n + 2))
include hτ hker

/-- A finitely generated ideal of the limit which contains `J` at level one contains `J` at every
positive level. -/
private theorem map_ker_π_zero_le (K : Ideal R) (hKfg : K.FG)
    (hK : (RingHom.ker (π 0)).map (π 1) ≤ K.map (π 1)) (n : ℕ) :
    (RingHom.ker (π 0)).map (π (n + 1)) ≤ K.map (π (n + 1)) := by
  have htr (n : ℕ) (I : Ideal R) : (I.map (π (n + 1))).map (τ n) = I.map (π n) := by
    rw [Ideal.map_map, h.comp_eq]
  induction n with
  | zero => exact hK
  | succ n ih =>
    set J := (RingHom.ker (π 0)).map (π (n + 2)) with hJ
    have hsq : J ≤ K.map (π (n + 2)) ⊔ J ^ 2 := by
      refine (Ideal.le_comap_map (f := τ (n + 1))).trans ?_
      rw [htr]
      refine (Ideal.comap_mono ih).trans ?_
      rw [← htr (n + 1) K, Ideal.comap_map_of_surjective _ (hτ (n + 1)),
        ← RingHom.ker_eq_comap_bot, hker]
      exact sup_le_sup_left (Ideal.pow_le_pow_right (by omega)) _
    have hnil : J ^ (n + 3) = ⊥ := by
      rw [hJ, ← htr (n + 2), ← Ideal.map_pow, ← hker (n + 1), Ideal.map_eq_bot_iff_le_ker]
    -- `J` is nilpotent, so `A (n + 2)` is `J`-adically complete and Nakayama's lemma applies.
    have : IsAdicComplete J (A (n + 2)) :=
      isAdicComplete_of_pow_smul_eq_bot (k := n + 3) (by simp [hnil])
    exact Submodule.le_of_le_sup_smul_of_fg (I := J) (hKfg.map _) (by rwa [smul_eq_mul, ← sq])

variable (hfg : (RingHom.ker (τ 0)).FG)
include hfg

/-- A finitely generated ideal of the limit has the same image as `J` in each `Aₙ`. -/
private theorem exists_fg_map_eq : ∃ K : Ideal R, K.FG ∧
    ∀ n, K.map (π n) = (RingHom.ker (π 0)).map (π n) := by
  have hsurj := h.π_surjective hτ
  have hone := h.map_ker_π_zero_one hτ
  obtain ⟨s, hs, hspan⟩ := Submodule.fg_def.1 hfg
  choose g hg using hsurj 1
  let K : Ideal R := Ideal.span (g '' s)
  have hK1 : K.map (π 1) = RingHom.ker (τ 0) := by
    rw [Ideal.map_span, Set.image_image, Set.image_congr fun a _ ↦ hg a, Set.image_id']
    exact hspan
  have hK0 : K ≤ RingHom.ker (π 0) := Ideal.span_le.2 fun x ⟨a, ha, hax⟩ ↦ by
    rw [SetLike.mem_coe, RingHom.mem_ker, ← h.τ_π 0, ← hax, hg]
    exact RingHom.mem_ker.1 (hspan ▸ Ideal.subset_span ha)
  refine ⟨K, Submodule.fg_span (hs.image g), fun n ↦ (Ideal.map_mono hK0).antisymm ?_⟩
  obtain _ | n := n
  · rw [Ideal.map_eq_bot_iff_le_ker _ |>.2 le_rfl]
    exact bot_le
  exact h.map_ker_π_zero_le hτ hker K (Submodule.fg_span (hs.image g)) (hone.trans hK1.symm).le n

omit hfg in
/-- The tower of modules is `K`-adic when `K` has the same images as `J`. -/
private theorem isAdicSystem_moduleTower (K : Ideal R)
    (hmap : ∀ n, K.map (π n) = (RingHom.ker (π 0)).map (π n)) :
    (moduleTower h).IsAdicSystem K := by
  let (n : ℕ) : Algebra R (A n) := (π n).toAlgebra
  have hker' (n : ℕ) : RingHom.ker (τ n) = (K ^ (n + 1)).map (π (n + 1)) := by
    rw [Ideal.map_pow, hmap]
    obtain _ | n := n
    · exact (h.map_ker_π_zero_one hτ).symm.trans (pow_one _).symm
    · exact hker n
  refine ⟨fun n y ↦ ?_, fun n ↦ ?_⟩
  · obtain ⟨z, hz⟩ := hτ n y
    exact ⟨z, (moduleTower_transition h n z).trans hz⟩
  -- The terms of `moduleTower` are the rings `Aₙ`, which `rw` does not see through the functor.
  change _ = (K ^ (n + 1) • ⊤ : Submodule R (A (n + 1)))
  rw [Ideal.smul_top_eq_map]
  refine Submodule.ext fun (x : A (n + 1)) ↦ ?_
  -- Identify the term of the functor with `A n`, and `algebraMap R (A (n + 1))` with `π (n + 1)`.
  change (moduleTower h).transition n x = (0 : A n) ↔ x ∈ (K ^ (n + 1)).map (π (n + 1))
  rw [moduleTower_transition, ← hker', RingHom.mem_ker]
  -- The two sides differ only in how membership in the restricted ideal is written.
  exact Iff.rfl

/-- The limit is complete for a finitely generated ideal whose powers are the kernels. -/
private theorem exists_fg_ker_π_eq_pow : ∃ K : Ideal R,
    K.FG ∧ IsAdicComplete K R ∧ ∀ n, RingHom.ker (π n) = K ^ (n + 1) := by
  obtain ⟨K, hK, hmap⟩ := h.exists_fg_map_eq hτ hker hfg
  have hF := h.isAdicSystem_moduleTower hτ hker K hmap
  have := hF.isAdicComplete_lim hK
  have hR : IsAdicComplete K R := .of_linearEquiv (limEquiv h).symm
  refine ⟨K, hK, hR, fun n ↦ Ideal.ext fun r ↦ ?_⟩
  have hr := SetLike.ext_iff.1 (hF.ker_limπ n) (limEquiv h r)
  rw [LinearMap.mem_ker, limπ_limEquiv] at hr
  have hmap' : (K ^ (n + 1) • (⊤ : Submodule R R)).map (limEquiv h).toLinearMap =
      K ^ (n + 1) • ⊤ := by
    rw [Submodule.map_smul'', Submodule.map_top, LinearEquiv.range]
  refine hr.trans ?_
  rw [← hmap', Submodule.mem_map_equiv, LinearEquiv.symm_apply_apply, smul_eq_mul, Ideal.mul_top]

/-- The three conclusions for the ideal `J = ker (R → A₀)` itself. -/
private theorem ker_π_zero_fg_complete : (RingHom.ker (π 0)).FG ∧
    IsAdicComplete (RingHom.ker (π 0)) R ∧
    ∀ n, RingHom.ker (π n) = RingHom.ker (π 0) ^ (n + 1) := by
  obtain ⟨K, hK, hR, hpow⟩ := h.exists_fg_ker_π_eq_pow hτ hker hfg
  rw [hpow 0, zero_add, pow_one]
  exact ⟨hK, hR, hpow⟩

/-- Let `R` be the limit of an adic tower: the transitions are surjective (`hτ`), for `n ≥ 1` the
kernel of `Aₙ₊₁ → Aₙ` is the `(n + 1)`-st power of the image of `J = ker (R → A₀)` (`hker`) and
the kernel of `A₁ → A₀` is finitely generated (`hfg`). Then `ker (R → Aₙ) = J ^ (n + 1)`. -/
theorem ker_π_eq_pow (n : ℕ) : RingHom.ker (π n) = RingHom.ker (π 0) ^ (n + 1) :=
  (h.ker_π_zero_fg_complete hτ hker hfg).2.2 n

/-- Let `R` be the limit of an adic tower: the transitions are surjective (`hτ`), for `n ≥ 1` the
kernel of `Aₙ₊₁ → Aₙ` is the `(n + 1)`-st power of the image of `J = ker (R → A₀)` (`hker`) and
the kernel of `A₁ → A₀` is finitely generated (`hfg`). Then `J` is finitely generated. -/
theorem fg_ker_π_zero : (RingHom.ker (π 0)).FG :=
  (h.ker_π_zero_fg_complete hτ hker hfg).1

/-- Let `R` be the limit of an adic tower: the transitions are surjective (`hτ`), for `n ≥ 1` the
kernel of `Aₙ₊₁ → Aₙ` is the `(n + 1)`-st power of the image of `J = ker (R → A₀)` (`hker`) and
the kernel of `A₁ → A₀` is finitely generated (`hfg`). Then `R` is `J`-adically complete. -/
theorem isAdicComplete_ker_π_zero : IsAdicComplete (RingHom.ker (π 0)) R :=
  (h.ker_π_zero_fg_complete hτ hker hfg).2.1

end TauCeti.IsRingTowerLimit
