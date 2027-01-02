/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.AdicRing.Basic
public import TauCeti.RingTheory.TowerLimit
import TauCeti.Algebra.Category.ModuleCat.Tower.Completion
import TauCeti.Algebra.Module.Submodule.Pointwise
import TauCeti.RingTheory.AdicCompletion.Basic
import TauCeti.RingTheory.Ideal.Maps
import TauCeti.RingTheory.TowerLimit.Module
import TauCeti.RingTheory.TowerLimit.Topology
import TauCeti.Topology.Algebra.Ring.Basic

/-!
# The limit of an adic tower of rings

Let `R` be the limit of a tower `A₀ ← A₁ ← ⋯` of commutative rings with projections `π n`, and let
`ε n : Aₙ → A₀` be the composite transitions, that is `ε n ∘ π n = π 0` (`hε`). The tower is called
*adic* here if all transitions are surjective (`hτ`), the kernel of `Aₙ₊₁ → Aₙ` is
`ker (ε (n + 1)) ^ (n + 1)` (`hker`) and the kernel of `A₁ → A₀` is finitely generated (`hfg`).

## Main results

Under the hypotheses above, for `J = ker (R → A₀)`:

* `TauCeti.IsRingTowerLimit.ker_π_eq_pow`: the kernel of `R → Aₙ` is `J ^ (n + 1)`.
* `TauCeti.IsRingTowerLimit.fg_ker_π_zero`: `J` is finitely generated.
* `TauCeti.IsRingTowerLimit.isAdicComplete_ker_π_zero`: `R` is `J`-adically complete.
* `TauCeti.IsRingTowerLimit.isAdic_ker_π_zero`, `TauCeti.IsRingTowerLimit.isAdicRing`: the
  inverse-limit topology of discrete `Aₙ` is `J`-adic, and `R` is an adic ring.

## References

* Grothendieck–Dieudonné, *EGA I*, Ch. 0, 7.2.7–7.2.8 and Ch. I, 10.6.3.
-/

public section

namespace TauCeti.IsRingTowerLimit

variable {A : ℕ → Type*} [∀ n, CommRing (A n)] {τ : ∀ n, A (n + 1) →+* A n}
  {R : Type*} [CommRing R]

section Algebra

variable [∀ n, Algebra R (A n)] (h : IsRingTowerLimit τ fun n ↦ algebraMap R (A n))
  (hτ : ∀ n, Function.Surjective (τ n)) {J : Ideal R}
  (hker : ∀ n, RingHom.ker (τ n) = (J.map (algebraMap R (A (n + 1)))) ^ (n + 1))
include h hτ hker

/-- An ideal of the limit which contains `J` at level one contains `J` at every positive level. -/
private theorem map_le_map_of_one {K : Ideal R}
    (hK : J.map (algebraMap R (A 1)) ≤ K.map (algebraMap R (A 1))) (n : ℕ) :
    J.map (algebraMap R (A (n + 1))) ≤ K.map (algebraMap R (A (n + 1))) := by
  have htr (n : ℕ) (I : Ideal R) :
      (I.map (algebraMap R (A (n + 1)))).map (τ n) = I.map (algebraMap R (A n)) := by
    rw [Ideal.map_map, h.comp_eq]
  induction n with
  | zero => exact hK
  | succ n ih =>
    set L := J.map (algebraMap R (A (n + 2))) with hL
    have hsq : L ≤ K.map (algebraMap R (A (n + 2))) ⊔ L • L := by
      rw [← htr (n + 1) J, ← htr (n + 1) K, Ideal.map_le_iff_le_comap,
        Ideal.comap_map_of_surjective _ (hτ (n + 1)), ← RingHom.ker_eq_comap_bot, hker] at ih
      exact ih.trans (sup_le_sup_left ((Ideal.pow_le_pow_right (by omega)).trans (sq L).le) _)
    have hnil : L ^ (n + 3) = ⊥ := by
      rw [hL, ← htr (n + 2), ← Ideal.map_pow, ← hker (n + 2), Ideal.map_eq_bot_iff_le_ker]
    simpa [hnil] using Submodule.le_sup_pow_smul hsq (n + 3)

/-- The tower of modules is `K`-adic when `K` has the same images as `J`. -/
private theorem isAdicSystem_moduleTower {K : Ideal R}
    (hK : ∀ n, K.map (algebraMap R (A n)) = J.map (algebraMap R (A n))) :
    h.moduleTower.IsAdicSystem K where
  transition_surjective n y := (hτ n y).imp fun z hz ↦ (h.moduleTower_transition_apply n z).trans hz
  ker_transition n := by
    have hx (x : A (n + 1)) : x ∈ (K ^ (n + 1) • ⊤ : Submodule R (A (n + 1))) ↔ τ n x = 0 := by
      rw [Ideal.smul_top_eq_map, Submodule.restrictScalars_mem, Ideal.map_pow, hK, ← hker,
        RingHom.mem_ker]
    exact Submodule.ext fun x ↦ LinearMap.mem_ker.trans <|
      (h.moduleTower_transition_apply n x).congr_left.trans (hx x).symm

/-- The limit is complete for a finitely generated ideal whose powers are the kernels. -/
private theorem exists_fg_ker_eq_pow (hfg : (J.map (algebraMap R (A 1))).FG)
    (hJ : J = RingHom.ker (algebraMap R (A 0))) : ∃ K : Ideal R,
    K.FG ∧ IsAdicComplete K R ∧ ∀ n, RingHom.ker (algebraMap R (A n)) = K ^ (n + 1) := by
  obtain ⟨K, hKJ, hK, hK1⟩ := Ideal.exists_fg_le_map_of_le_map hfg le_rfl
  have hF := h.isAdicSystem_moduleTower hτ hker (K := K) fun n ↦ (Ideal.map_mono hKJ).antisymm <| by
    obtain _ | n := n
    · exact (Ideal.map_eq_bot_iff_le_ker _ |>.2 hJ.le).le.trans bot_le
    · exact h.map_le_map_of_one hτ hker hK1 n
  have := hF.isAdicComplete_lim hK
  refine ⟨K, hK, .of_linearEquiv h.limEquiv.symm, fun n ↦ Ideal.ext fun r ↦ ?_⟩
  have hn : LinearMap.ker (h.moduleTower.limπ n ∘ₗ h.limEquiv.toLinearMap) = K ^ (n + 1) := by
    rw [LinearMap.ker_comp, hF.ker_limπ, Submodule.comap_smul'' h.limEquiv.injective
      (by rw [LinearEquiv.range]), Submodule.comap_top, smul_eq_mul, Ideal.mul_top]
  have hr := (h.moduleTower.limπ_apply n (h.limEquiv r)).trans (h.coe_limEquiv_apply r n)
  rw [← hn]
  exact RingHom.mem_ker.trans (hr.congr_left.symm.trans LinearMap.mem_ker.symm)

end Algebra

variable {π : ∀ n, R →+* A n} (h : IsRingTowerLimit τ π) {ε : ∀ n, A n →+* A 0}
  (hε : ∀ n, (ε n).comp (π n) = π 0) (hτ : ∀ n, Function.Surjective (τ n))
  (hker : ∀ n, RingHom.ker (τ n) = RingHom.ker (ε (n + 1)) ^ (n + 1))
  (hfg : (RingHom.ker (τ 0)).FG)
include h hε hτ hker hfg

/-- The three algebraic conclusions for the ideal `J = ker (R → A₀)`. -/
private theorem ker_π_zero_fg_complete : (RingHom.ker (π 0)).FG ∧
    IsAdicComplete (RingHom.ker (π 0)) R ∧
    ∀ n, RingHom.ker (π n) = RingHom.ker (π 0) ^ (n + 1) := by
  let (n : ℕ) : Algebra R (A n) := (π n).toAlgebra
  have hmap (n : ℕ) : (RingHom.ker (π 0)).map (π n) = RingHom.ker (ε n) := by
    rw [← hε n, RingHom.map_ker_comp (ε n) (h.π_surjective hτ n)]
  obtain ⟨K, hK, hR, hpow⟩ := exists_fg_ker_eq_pow (J := RingHom.ker (π 0)) h hτ
    (fun n ↦ (hker n).trans (congrArg (· ^ (n + 1)) (hmap (n + 1)).symm))
    ((((hker 0).trans (pow_one _)).trans (hmap 1).symm) ▸ hfg) rfl
  have h0 : RingHom.ker (π 0) = K := (hpow 0).trans (pow_one K)
  exact h0 ▸ ⟨hK, hR, hpow⟩

/-- In an adic tower with limit `R`, the kernel of `R → Aₙ` is the `(n + 1)`-st power of
`J = ker (R → A₀)`. With `RingHom.quotientEquivOfEqKer` this gives `R ⧸ J ^ (n + 1) ≃+* Aₙ`. -/
theorem ker_π_eq_pow (n : ℕ) : RingHom.ker (π n) = RingHom.ker (π 0) ^ (n + 1) :=
  (h.ker_π_zero_fg_complete hε hτ hker hfg).2.2 n

/-- In an adic tower with limit `R`, the kernel of `R → A₀` is finitely generated. -/
theorem fg_ker_π_zero : (RingHom.ker (π 0)).FG :=
  (h.ker_π_zero_fg_complete hε hτ hker hfg).1

/-- The limit `R` of an adic tower is adically complete for the kernel of `R → A₀`. -/
theorem isAdicComplete_ker_π_zero : IsAdicComplete (RingHom.ker (π 0)) R :=
  (h.ker_π_zero_fg_complete hε hτ hker hfg).2.1

variable [∀ n, TopologicalSpace (A n)] [∀ n, DiscreteTopology (A n)] [TopologicalSpace R]
  (hπ : Topology.IsInducing fun r n ↦ π n r)
include hπ

/-- The inverse-limit topology (`hπ`) on the limit `R` of an adic tower of discrete rings is the
adic topology of the kernel of `R → A₀`. -/
theorem isAdic_ker_π_zero : IsAdic (RingHom.ker (π 0)) := by
  have : IsTopologicalRing R := hπ.isTopologicalRing (RingHom.pi π)
  have hb := h.hasBasis_nhds_zero hπ
  have hpow := h.ker_π_eq_pow hε hτ hker hfg
  refine isAdic_iff.2 ⟨fun n ↦ (RingHom.ker (π 0) ^ n).toAddSubgroup.isOpen_of_mem_nhds (g := 0) <|
    hb.mem_iff.2 ⟨n, trivial, fun r hr ↦ ?_⟩, fun s hs ↦ ?_⟩
  · exact Ideal.pow_le_pow_right n.le_succ (hpow n ▸ hr)
  · obtain ⟨n, -, hn⟩ := hb.mem_iff.1 hs
    exact ⟨n + 1, fun r hr ↦ hn ((hpow n).symm ▸ hr :)⟩

/-- With the inverse-limit topology, the limit of an adic tower of discrete rings is adic. -/
theorem isAdicRing [IsTopologicalRing R] : IsAdicRing R :=
  ⟨_, h.fg_ker_π_zero hε hτ hker hfg, h.isAdic_ker_π_zero hε hτ hker hfg hπ,
    h.isAdicComplete_ker_π_zero hε hτ hker hfg⟩

end TauCeti.IsRingTowerLimit
