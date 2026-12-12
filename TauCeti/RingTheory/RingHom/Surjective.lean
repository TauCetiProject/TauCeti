/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.Finiteness.Defs
public import Mathlib.RingTheory.Ideal.Maps
import Mathlib.RingTheory.Artinian.Module
import Mathlib.RingTheory.Finiteness.Basic
import Mathlib.RingTheory.Ideal.Quotient.Operations
import TauCeti.RingTheory.Artinian.Quotient
import TauCeti.RingTheory.Finiteness.Nakayama.Basic

/-!
# Surjectivity of finite ring maps, checked at maximal ideals

Let `f : R → S` be a finite ring map. By Nakayama's lemma, `f` is surjective as soon as it is
surjective modulo `𝔪 S` for every maximal ideal `𝔪` of `R`
(`RingHom.Finite.surjective_of_forall_exists_sub_mem_map`).

Surjectivity modulo `𝔪 S` can in turn be read off the maximal ideals of `S` when at most one of
them lies over each maximal ideal of `R`. The quotient `S ⧸ 𝔪 S` is finite over the field `R ⧸ 𝔪`,
hence Artinian, so its Jacobson radical is nilpotent. If `𝔫` is the only maximal ideal of `S` over
`𝔪`, then `𝔫` is the Jacobson radical of `𝔪 S`, and some power `𝔫ᵏ` lies in `𝔪 S`. So if `f` is
surjective modulo every power of every maximal ideal of `S`, then `f` is surjective
(`RingHom.Finite.surjective_of_forall_exists_sub_mem_pow`). Neither the condition on maximal
ideals nor finiteness can be dropped: the diagonal `K → K × K` of a field is finite and surjective
modulo every power of both maximal ideals of `K × K`, and the inclusion of `ℤ_(p)` in `ℤ_p` is
surjective modulo every power of the maximal ideal of `ℤ_p`, but neither map is surjective.

The second criterion is what shows that a finite locally closed immersion of affinoid spaces is a
closed immersion: there the surjectivity modulo powers of maximal ideals comes from the
surjectivity of the stalk maps.

## Main results

* `RingHom.Finite.surjective_of_forall_exists_sub_mem_map`: a finite ring map that is surjective
  modulo `𝔪 S` for every maximal ideal `𝔪` of `R` is surjective.
* `RingHom.Finite.surjective_of_forall_exists_sub_mem_pow`: a finite ring map that is injective on
  maximal ideals and surjective modulo every power of every maximal ideal of `S` is surjective.
-/

public section

namespace RingHom.Finite

variable {R S : Type*} [CommRing R] [CommRing S] {f : R →+* S}

/-- **Surjectivity of a finite ring map is checked modulo maximal ideals.** A finite ring map
`f : R → S` that is surjective modulo `𝔪 S` for every maximal ideal `𝔪` of `R` is surjective. -/
theorem surjective_of_forall_exists_sub_mem_map (hf : f.Finite)
    (h : ∀ m : Ideal R, m.IsMaximal → ∀ s : S, ∃ r : R, s - f r ∈ m.map f) :
    Function.Surjective f := by
  algebraize [f]
  -- The cokernel `Q = S ⧸ f(R)` is a finite `R`-module with `Q = 𝔪 Q` for every maximal `𝔪`.
  set P := LinearMap.range (Algebra.linearMap R S)
  have : Module.Finite R (S ⧸ P) := Module.Finite.quotient R P
  have htop : (⊤ : Submodule R (S ⧸ P)) = ⊥ := by
    refine Submodule.eq_bot_of_forall_isMaximal_le_smul Module.Finite.fg_top fun m hm q _ ↦ ?_
    obtain ⟨s, rfl⟩ := P.mkQ_surjective q
    obtain ⟨r, hr⟩ := h m hm s
    have hsr : P.mkQ s = P.mkQ (s - algebraMap R S r) := by
      have hr0 : P.mkQ (algebraMap R S r) = 0 := (Submodule.Quotient.mk_eq_zero P).mpr ⟨r, rfl⟩
      rw [map_sub, hr0, sub_zero]
    have hr' : s - algebraMap R S r ∈ (m • ⊤ : Submodule R S) := by
      rw [Ideal.smul_top_eq_map, Submodule.restrictScalars_mem]
      exact hr
    have hle : (m • ⊤ : Submodule R S).map P.mkQ ≤ m • ⊤ := by
      rw [Submodule.map_smul'']
      exact smul_mono_right _ le_top
    exact hsr ▸ hle (Submodule.mem_map_of_mem hr')
  exact fun s ↦ (Submodule.Quotient.mk_eq_zero P).mp ((Submodule.eq_bot_iff _).mp htop _ trivial)

/-- **Surjectivity of a finite ring map is checked modulo powers of maximal ideals.** Let
`f : R → S` be a finite ring map such that distinct maximal ideals of `S` lie over distinct ideals
of `R`. If `f` is surjective modulo `𝔫ᵏ` for every maximal ideal `𝔫` of `S` and every `k`, then `f`
is surjective. -/
theorem surjective_of_forall_exists_sub_mem_pow (hf : f.Finite)
    (hinj : ∀ 𝔫 𝔫' : Ideal S, 𝔫.IsMaximal → 𝔫'.IsMaximal → 𝔫.comap f = 𝔫'.comap f → 𝔫 = 𝔫')
    (h : ∀ 𝔫 : Ideal S, 𝔫.IsMaximal → ∀ (k : ℕ) (s : S), ∃ r : R, s - f r ∈ 𝔫 ^ k) :
    Function.Surjective f := by
  refine hf.surjective_of_forall_exists_sub_mem_map fun m hm s ↦ ?_
  by_cases htop : m.map f = ⊤
  · exact ⟨0, by simp [htop]⟩
  obtain ⟨𝔫, h𝔫, hm𝔫⟩ := Ideal.exists_le_maximal _ htop
  -- Every maximal ideal containing `𝔪 S` lies over `𝔪`, so it is `𝔫`, which is therefore the
  -- Jacobson radical of `𝔪 S`.
  have hover : ∀ 𝔫' : Ideal S, 𝔫'.IsMaximal → m.map f ≤ 𝔫' → 𝔫'.comap f = m :=
    fun 𝔫' h𝔫' hle ↦ (hm.eq_of_le (Ideal.comap_ne_top f h𝔫'.ne_top)
      (Ideal.map_le_iff_le_comap.mp hle)).symm
  have hjac : 𝔫 ≤ (m.map f).jacobson := le_sInf fun 𝔫' ⟨hle, h𝔫'⟩ ↦
    (hinj 𝔫 𝔫' h𝔫 h𝔫' ((hover 𝔫 h𝔫 hm𝔫).trans (hover 𝔫' h𝔫' hle).symm)).le
  -- `S ⧸ 𝔪 S` is finite over the field `R ⧸ 𝔪`, hence Artinian.
  algebraize [f]
  have : Module.Finite R (S ⧸ m.map (algebraMap R S)) :=
    Module.Finite.quotient R (m.map (algebraMap R S) : Submodule S S)
  have : Module.Finite (R ⧸ m) (S ⧸ m.map (algebraMap R S)) :=
    Module.Finite.of_restrictScalars_finite R _ _
  have : IsArtinianRing (R ⧸ m) :=
    letI := Ideal.Quotient.field m
    inferInstance
  have : IsArtinianRing (S ⧸ m.map (algebraMap R S)) := IsArtinianRing.of_finite (R ⧸ m) _
  obtain ⟨k, hk⟩ := (m.map (algebraMap R S)).exists_jacobson_pow_le_of_isArtinianRing_quotient
  obtain ⟨r, hr⟩ := h 𝔫 h𝔫 k s
  exact ⟨r, hk (Ideal.pow_right_mono hjac k hr)⟩

end RingHom.Finite
