/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.Padics.UnipotentHom
public import TauCeti.RepresentationTheory.Exp.Monodromy
public import TauCeti.RingTheory.Nilpotent.QuasiUnipotent
import TauCeti.Algebra.Module.Rat
import Mathlib.NumberTheory.Padics.ProperSpace
import Mathlib.Topology.Algebra.Ring.Compact

/-!
# Exponential monodromy for a character to the `ℓ`-adic integers

Let `I` be a compact topological group with a continuous surjective homomorphism `t : I → ℤ_ℓ`, for
example the inertia group of a local field with its `ℓ`-adic tame character. Let `ρ` be a
representation of `I` over a topological `ℚ_ℓ`-algebra `E`, continuous in each vector, such that on
an open subgroup `J` of `I` the kernel of `t` acts trivially and each element acts by a
quasi-unipotent automorphism. Then `ρ` has exponential monodromy for `t`: there is a nilpotent `N`
with `ρ σ = exp (t σ • N)` on an open subgroup.

On `J` the action factors through the image of `t`, which has finite index in `ℤ_ℓ`. For a suitable
nonzero integer `c` this gives a homomorphism `y ↦ ρ (t⁻¹ (c y))` from `ℤ_ℓ` with unipotent value at
`1`, which is `y ↦ exp (y • L)` by `MonoidHom.padicInt_coe_apply_eq_exp_smul_log`, and `N = c⁻¹ L`.

## Main results

* `Representation.exists_hasExpMonodromy`: existence of the exponential monodromy.

## References

* P. Deligne, *Les constantes des équations fonctionnelles des fonctions L*, in
  *Modular functions of one variable II*, Lecture Notes in Math. 349 (1973), §8.
-/

public section

open IsNilpotent Multiplicative

namespace Representation

variable {ℓ : ℕ} [Fact ℓ.Prime] {I E V : Type*} [Group I] [TopologicalSpace I]
  [IsTopologicalGroup I] [CompactSpace I] [CommRing E] [AddCommGroup V] [Module E V]
  [TopologicalSpace V]

/-- Let `t : I → ℤ_ℓ` be a continuous surjective character and `J` an open subgroup on which the
kernel of `t` acts trivially. If `c ℤ_ℓ ⊆ t(J)`, then `y ↦ ρ (t⁻¹ (c y))` is a homomorphism from
`ℤ_ℓ`, continuous in each vector. -/
private theorem exists_padicInt_hom {ρ : Representation E I V} (hρ : ∀ v, Continuous (ρ · v))
    {t : I →ₜ* Multiplicative ℤ_[ℓ]} {J : Subgroup I} (hJ : IsOpen (J : Set I))
    (hker : ∀ σ ∈ J, t σ = 1 → ρ σ = 1) {c : ℕ} (hc : ∀ y, y ^ c ∈ J.map t.toMonoidHom) :
    ∃ h : Multiplicative ℤ_[ℓ] →* (Module.End E V)ˣ,
      (∀ v, Continuous fun x : ℤ_[ℓ] ↦ (h (ofAdd x) : Module.End E V) v) ∧
      ∀ y, ∀ σ ∈ J, t σ = y ^ c → (h y : Module.End E V) = ρ σ := by
  let s : J →* J.map t.toMonoidHom := t.toMonoidHom.subgroupMap J
  have hs : Function.Surjective s := t.toMonoidHom.subgroupMap_surjective J
  let r : J →* (Module.End E V)ˣ := ρ.toHomUnits.comp J.subtype
  have hr (σ : J) : (r σ : Module.End E V) = ρ σ := rfl
  have hsr : s.ker ≤ r.ker := fun σ hσ ↦ Units.ext <|
    hker σ σ.property (congrArg Subtype.val (MonoidHom.mem_ker.1 hσ))
  let h₀ := s.liftOfSurjective hs ⟨r, hsr⟩
  have hh₀ (σ : J) : h₀ (s σ) = r σ := s.liftOfRightInverse_comp_apply _ _ ⟨r, hsr⟩ σ
  let g : Multiplicative ℤ_[ℓ] →* J.map t.toMonoidHom := (powMonoidHom c).codRestrict _ hc
  -- `s` is a quotient map, as `J` is compact, so `h₀` is continuous in each vector.
  have : CompactSpace J := isCompact_iff_compactSpace.1 (J.isClosed_of_isOpen hJ).isCompact
  have hsc : Continuous s := (t.continuous.comp continuous_subtypeVal).subtype_mk _
  have hquot := hsc.isClosedMap.isQuotientMap hsc hs
  refine ⟨h₀.comp g, fun v ↦ ?_, fun y σ hσ hy ↦ ?_⟩
  · have hcont : Continuous fun z ↦ (h₀ z : Module.End E V) v := by
      rw [hquot.continuous_iff]
      simpa only [Function.comp_def, hh₀, hr] using (hρ v).comp continuous_subtypeVal
    exact hcont.comp ((continuous_pow c).comp continuous_ofAdd |>.subtype_mk _)
  · have hg : g y = s ⟨σ, hσ⟩ := Subtype.ext hy.symm
    rw [MonoidHom.comp_apply, hg, hh₀, hr]

variable [TopologicalSpace E] [ContinuousMul E] [Algebra ℚ_[ℓ] E] [ContinuousSMul ℚ_[ℓ] E]
  [Module ℚ V] [ContinuousAdd V] [ContinuousSMul E V] [T2Space V]

/-- **Existence of the exponential monodromy.** Let `t : I → ℤ_ℓ` be a continuous surjective
character of a compact group and `ρ` a representation of `I` which is continuous in each vector.
Assume that on an open subgroup `J` the kernel of `t` acts trivially and each element acts by a
quasi-unipotent automorphism. Then there is a nilpotent `N` such that `ρ σ = exp (t σ • N)` on an
open subgroup. -/
theorem exists_hasExpMonodromy {ρ : Representation E I V} (hρ : ∀ v, Continuous (ρ · v))
    {t : I →ₜ* Multiplicative ℤ_[ℓ]} (ht : Function.Surjective t) {J : Subgroup I}
    (hJ : IsOpen (J : Set I)) (hker : ∀ σ ∈ J, t σ = 1 → ρ σ = 1)
    (hqu : ∀ σ ∈ J, (ρ.toHomUnits σ).IsQuasiUnipotent) :
    ∃ N, ρ.HasExpMonodromy (fun σ ↦ algebraMap ℚ_[ℓ] E ((t σ).toAdd : ℤ_[ℓ])) N := by
  have : Finite (I ⧸ J) := J.quotient_finite_of_isOpen hJ
  set H := J.map t.toMonoidHom
  have hH : H.index ≠ 0 := ne_zero_of_dvd_ne_zero J.index_ne_zero_of_finite (J.index_map_dvd ht)
  -- `σ₀ ∈ J` maps to the index `d` of `t(J)`, and a power `σ₀ ^ m` acts unipotently.
  obtain ⟨σ₀, hσ₀, htσ₀⟩ := H.pow_index_mem (ofAdd (1 : ℤ_[ℓ]))
  obtain ⟨m, hm, hu⟩ := Units.isQuasiUnipotent_iff.1 (hqu σ₀ hσ₀)
  set c := H.index * m
  have hc : c ≠ 0 := mul_ne_zero hH hm
  obtain ⟨h, hcont, hh⟩ := exists_padicInt_hom hρ hJ hker (c := c) fun y ↦ by
    rw [pow_mul]
    exact H.pow_mem (H.pow_index_mem y) m
  have h1 : (h (ofAdd 1) : Module.End E V) = ρ (σ₀ ^ m) := hh _ _ (J.pow_mem hσ₀ m) <| by
    rw [map_pow, pow_mul]
    exact congrArg (· ^ m) htσ₀
  have hu' : IsNilpotent ((h (ofAdd 1) : Module.End E V) - 1) := by
    rw [h1, ← ρ.coe_toHomUnits, map_pow]
    exact hu
  refine ⟨(c : ℚ)⁻¹ • log (h (ofAdd 1) : Module.End E V), (isNilpotent_log hu').smul _,
    J ⊓ (Ideal.span {(c : ℤ_[ℓ])}).toAddSubgroup.toSubgroup.comap t.toMonoidHom,
    hJ.inter ?_, ?_⟩
  · have hI : Ideal.span {(c : ℤ_[ℓ])} ≠ ⊥ :=
      Ideal.span_singleton_eq_bot.not.2 (Nat.cast_ne_zero.2 hc)
    exact (IsDedekindDomain.isOpen_of_ne_bot hI).preimage (continuous_toAdd.comp t.continuous)
  · rintro σ ⟨hσ, hσc⟩
    rw [SetLike.mem_coe, Subgroup.mem_toSubmonoid, Subgroup.mem_comap,
      Multiplicative.mem_toSubgroup, Submodule.mem_toAddSubgroup,
      ContinuousMonoidHom.coe_toMonoidHom, MonoidHom.coe_ofClass] at hσc
    obtain ⟨y, hy⟩ := Ideal.mem_span_singleton'.1 hσc
    have htσ : t σ = ofAdd y ^ c := toAdd.injective <| by
      rw [← hy, toAdd_pow, toAdd_ofAdd, nsmul_eq_mul, Nat.cast_comm]
    rw [← hh _ σ hσ htσ, h.padicInt_coe_apply_eq_exp_smul_log hcont hu' y, ← hy]
    congr 1
    simp only [PadicInt.coe_mul, PadicInt.coe_natCast, map_mul, map_natCast, mul_smul,
      Nat.cast_smul_eq_nsmul]
    -- `c • (c : ℚ)⁻¹ • L = L`
    rw [smul_comm c, TauCeti.inv_natCast_smul_nsmul hc]

end Representation
