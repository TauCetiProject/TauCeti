/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.DividedPowers.SubDPIdeal
public import TauCeti.RingTheory.DividedPowers.Glue
import TauCeti.RingTheory.DividedPowers.DPMorphism
import TauCeti.RingTheory.DividedPowers.SubDPIdeal
import TauCeti.RingTheory.Ideal.Maps

/-!
# Compatibility of divided powers with a base

Let `γ` be a divided power structure on an ideal `I` of a commutative semiring `A`, let
`f : A →+* B` be a ring homomorphism and let `δ` be a divided power structure on an ideal `J` of
`B`. The ideal `I` need not map into `J`. Following Stacks, Definition 60.4.1 (tag 07HK), `δ` is
*compatible with `γ`* along `f` when the ideal `J ⊔ I.map f` carries a divided power structure `σ`
for which both `f : (A, I, γ) → (B, J ⊔ I.map f, σ)` and the identity
`(B, J, δ) → (B, J ⊔ I.map f, σ)` are divided power morphisms.

This is the notion of a divided power algebra *over a base* `(A, I, γ)` used in crystalline
cohomology, for instance to state the universal property of divided power envelopes relative to
`(A, I, γ)`. When `I.map f ≤ J`, compatibility just says that `f` is a divided power morphism;
when `B` is a ring, it says in general that `γ` extends to `I.map f` and that this extension agrees
with `δ` on `I.map f ⊓ J`.

## Main definitions

* `DividedPowers.IsCompatibleWith δ γ f`: `δ` is compatible with `γ` along `f`.
* `DividedPowers.IsCompatibleWith.dividedPowers`: the divided power structure `σ` on
  `J ⊔ I.map f` witnessing compatibility.

## Main results

* `DividedPowers.eq_of_isDPMorphism_sup_map`, `DividedPowers.IsCompatibleWith.existsUnique`,
  `DividedPowers.IsCompatibleWith.eq_dividedPowers_iff`: the structure `σ` is unique.
* `DividedPowers.IsCompatibleWith.isDPMorphism_dividedPowers_iff`: a ring map out of
  `(B, J ⊔ I.map f, σ)` is a divided power morphism exactly when it is one out of `(B, J, δ)` and
  its composite with `f` is one out of `(A, I, γ)`.
* `DividedPowers.isCompatibleWith_iff_exists_isDPMorphism`: `δ` is compatible with `γ` if and only
  if some divided power ideal of `B` receives both `f` and the identity of `B` as divided power
  morphisms.
* `DividedPowers.isCompatibleWith_iff_isDPMorphism`: if `I.map f ≤ J`, compatibility means that
  `f` is a divided power morphism from `γ` to `δ`.
* `DividedPowers.isCompatibleWith_iff_exists_extension`: `δ` is compatible with `γ` if and only if
  `γ` extends along `f` to `I.map f` and the extension agrees with `δ` on `I.map f ⊓ J`.
* `DividedPowers.isCompatibleWith_of_inf_eq_mul`: if `γ` extends to `I.map f` and
  `I.map f ⊓ J = I.map f * J`, then `δ` is compatible with `γ`.
* `DividedPowers.isCompatibleWith_bot`: every divided power structure is compatible with the
  divided powers of the zero ideal.

## References

* [Stacks Project, Section 60.4 (Tag 07HJ)](https://stacks.math.columbia.edu/tag/07HJ),
  Definition 60.4.1 (Tag 07HK) and the last paragraph of the section.
-/

public section

namespace DividedPowers

variable {A B : Type*} [CommSemiring A] [CommSemiring B] {I : Ideal A} {J : Ideal B}

/-- A divided power structure `δ` on an ideal `J` of `B` is *compatible* with a divided power
structure `γ` on an ideal `I` of `A` along `f : A →+* B` if the ideal `J ⊔ I.map f` carries a
divided power structure `σ` such that `f : (A, I, γ) → (B, J ⊔ I.map f, σ)` and the identity
`(B, J, δ) → (B, J ⊔ I.map f, σ)` are divided power morphisms (Stacks, Tag 07HK). -/
def IsCompatibleWith (δ : DividedPowers J) (γ : DividedPowers I) (f : A →+* B) : Prop :=
  ∃ θ : DividedPowers (J ⊔ I.map f), IsDPMorphism γ θ f ∧ IsDPMorphism δ θ (RingHom.id B)

variable {δ : DividedPowers J} {γ : DividedPowers I} {f : A →+* B}

/-- Two divided power structures on `J ⊔ I.map f` that both receive `f` from `γ` and the identity of
`B` from `δ` as divided power morphisms are equal. -/
theorem eq_of_isDPMorphism_sup_map {θ θ' : DividedPowers (J ⊔ I.map f)}
    (hγ : IsDPMorphism γ θ f) (hδ : IsDPMorphism δ θ (RingHom.id B))
    (hγ' : IsDPMorphism γ θ' f) (hδ' : IsDPMorphism δ θ' (RingHom.id B)) : θ = θ' := by
  refine (dpow_eq_from_gens θ θ' (J.sup_map_eq_span_union I f) ?_).symm
  rintro n b (hb | ⟨a, ha, rfl⟩)
  · rw [← RingHom.id_apply b, hδ.dpow_comp b hb, hδ'.dpow_comp b hb]
  · rw [hγ.dpow_comp a ha, hγ'.dpow_comp a ha]

/-- If divided powers `θ` on some ideal `K` of `B` receive `f` from `γ` and the identity of `B`
from `δ` as divided power morphisms, then so does their restriction to the sub-dp-ideal
`J ⊔ I.map f`. -/
private theorem isDPMorphism_restrict_sup_map [∀ x, Decidable (x ∈ J ⊔ I.map f)] {K : Ideal B}
    {θ : DividedPowers K} (hγ : IsDPMorphism γ θ f) (hδ : IsDPMorphism δ θ (RingHom.id B)) :
    IsDPMorphism γ ((isSubDPIdeal_sup_map hγ hδ).dividedPowers θ) f ∧
      IsDPMorphism δ ((isSubDPIdeal_sup_map hγ hδ).dividedPowers θ) (RingHom.id B) :=
  ⟨((isSubDPIdeal_sup_map hγ hδ).isDPMorphism_dividedPowers_iff θ le_sup_right).mpr hγ,
    ((isSubDPIdeal_sup_map hγ hδ).isDPMorphism_dividedPowers_iff θ
      (by rw [Ideal.map_id]; exact le_sup_left)).mpr hδ⟩

/-- `δ` is compatible with `γ` along `f` if and only if some divided power ideal `(K, θ)` of `B`
receives both `f : (A, I, γ) → (B, K, θ)` and the identity `(B, J, δ) → (B, K, θ)` as divided
power morphisms. -/
theorem isCompatibleWith_iff_exists_isDPMorphism :
    δ.IsCompatibleWith γ f ↔ ∃ (K : Ideal B) (θ : DividedPowers K),
      IsDPMorphism γ θ f ∧ IsDPMorphism δ θ (RingHom.id B) := by
  classical
  exact ⟨fun ⟨θ, hγ, hδ⟩ ↦ ⟨_, θ, hγ, hδ⟩,
    fun ⟨_, θ, hγ, hδ⟩ ↦ ⟨_, isDPMorphism_restrict_sup_map hγ hδ⟩⟩

namespace IsCompatibleWith

/-- The divided power structure on `J ⊔ I.map f` witnessing compatibility is unique. -/
theorem existsUnique (h : δ.IsCompatibleWith γ f) :
    ∃! θ : DividedPowers (J ⊔ I.map f), IsDPMorphism γ θ f ∧ IsDPMorphism δ θ (RingHom.id B) :=
  let ⟨θ, hθ⟩ := h
  ⟨θ, hθ, fun _ hθ' ↦ eq_of_isDPMorphism_sup_map hθ'.1 hθ'.2 hθ.1 hθ.2⟩

/-- The divided power structure `σ` on `J ⊔ I.map f` witnessing that `δ` is compatible with `γ`
along `f`. It is unique by `DividedPowers.IsCompatibleWith.eq_dividedPowers_iff`. -/
noncomputable def dividedPowers (h : δ.IsCompatibleWith γ f) : DividedPowers (J ⊔ I.map f) :=
  h.choose

variable (h : δ.IsCompatibleWith γ f)

/-- `f` is a divided power morphism from `(A, I, γ)` to `(B, J ⊔ I.map f, σ)`. -/
theorem isDPMorphism_dividedPowers : IsDPMorphism γ h.dividedPowers f :=
  h.choose_spec.1

/-- The identity of `B` is a divided power morphism from `(B, J, δ)` to `(B, J ⊔ I.map f, σ)`. -/
theorem isDPMorphism_id_dividedPowers : IsDPMorphism δ h.dividedPowers (RingHom.id B) :=
  h.choose_spec.2

/-- `σ` is the only divided power structure on `J ⊔ I.map f` receiving `f` from `γ` and the
identity of `B` from `δ` as divided power morphisms. -/
theorem eq_dividedPowers_iff (θ : DividedPowers (J ⊔ I.map f)) :
    θ = h.dividedPowers ↔ IsDPMorphism γ θ f ∧ IsDPMorphism δ θ (RingHom.id B) :=
  ⟨fun hθ ↦ hθ ▸ ⟨h.isDPMorphism_dividedPowers, h.isDPMorphism_id_dividedPowers⟩,
    fun hθ ↦ eq_of_isDPMorphism_sup_map hθ.1 hθ.2 h.isDPMorphism_dividedPowers
      h.isDPMorphism_id_dividedPowers⟩

/-- On `J`, the structure `σ` agrees with `δ`. -/
theorem dividedPowers_dpow_of_mem (n : ℕ) {b : B} (hb : b ∈ J) :
    h.dividedPowers.dpow n b = δ.dpow n b :=
  h.isDPMorphism_id_dividedPowers.dpow_comp b hb

/-- On the image of `I`, the structure `σ` is given by `σₙ(f a) = f (γₙ a)`. -/
theorem dividedPowers_dpow_map (n : ℕ) {a : A} (ha : a ∈ I) :
    h.dividedPowers.dpow n (f a) = f (γ.dpow n a) :=
  h.isDPMorphism_dividedPowers.dpow_comp a ha

/-- If divided powers `θ` on an ideal `K` of `B` receive `f` from `γ` and the identity of `B` from
`δ` as divided power morphisms, then `θ` restricts to `σ` on `J ⊔ I.map f`. -/
theorem dividedPowers_dpow_eq {K : Ideal B} {θ : DividedPowers K} (hγ : IsDPMorphism γ θ f)
    (hδ : IsDPMorphism δ θ (RingHom.id B)) (n : ℕ) {b : B} (hb : b ∈ J ⊔ I.map f) :
    h.dividedPowers.dpow n b = θ.dpow n b := by
  classical
  rw [← (h.eq_dividedPowers_iff _).mpr (isDPMorphism_restrict_sup_map hγ hδ),
    IsSubDPIdeal.dpow_eq_of_mem θ _ hb]

/-- When `I.map f ≤ J`, the structure `σ` on `J ⊔ I.map f = J` has the operations of `δ`. -/
theorem dividedPowers_dpow_of_map_le (hIJ : I.map f ≤ J) : h.dividedPowers.dpow = δ.dpow := by
  ext n b
  by_cases hb : b ∈ J
  · exact h.dividedPowers_dpow_of_mem n hb
  · rw [h.dividedPowers.dpow_null (by rwa [sup_of_le_left hIJ]), δ.dpow_null hb]

/-- **Universal property of `σ`.** A ring map `g : B →+* C` is a divided power morphism out of
`(B, J ⊔ I.map f, σ)` if and only if it is one out of `(B, J, δ)` and `g ∘ f` is one out of
`(A, I, γ)`. -/
theorem isDPMorphism_dividedPowers_iff {C : Type*} [CommSemiring C] {K : Ideal C}
    (κ : DividedPowers K) (g : B →+* C) :
    IsDPMorphism h.dividedPowers κ g ↔ IsDPMorphism δ κ g ∧ IsDPMorphism γ κ (g.comp f) := by
  refine ⟨fun hg ↦ ⟨?_, hg.comp κ h.isDPMorphism_dividedPowers⟩, fun ⟨hδ, hγ⟩ ↦ ?_⟩
  · simpa using hg.comp κ h.isDPMorphism_id_dividedPowers
  · refine IsDPMorphism.on_span h.dividedPowers κ (J.sup_map_eq_span_union I f) ?_ ?_
    · rintro s (hs | ⟨a, ha, rfl⟩)
      · exact hδ.ideal_comp (Ideal.mem_map_of_mem g hs)
      · exact hγ.ideal_comp (Ideal.mem_map_of_mem (g.comp f) ha)
    · rintro n s (hs | ⟨a, ha, rfl⟩)
      · rw [h.dividedPowers_dpow_of_mem n hs, hδ.dpow_comp s hs]
      · rw [h.dividedPowers_dpow_map n ha, ← RingHom.comp_apply, ← hγ.dpow_comp a ha,
          RingHom.comp_apply]

end IsCompatibleWith

/-- If `I.map f ≤ J`, then `δ` is compatible with `γ` along `f` if and only if `f` is a divided
power morphism from `(A, I, γ)` to `(B, J, δ)`. -/
theorem isCompatibleWith_iff_isDPMorphism (hIJ : I.map f ≤ J) :
    δ.IsCompatibleWith γ f ↔ IsDPMorphism γ δ f := by
  rw [isCompatibleWith_iff_exists_isDPMorphism]
  refine ⟨fun ⟨K, θ, hγ, hδ⟩ ↦ ⟨hIJ, fun {n} a ha ↦ ?_⟩, fun hf ↦ ⟨J, δ, hf, ?_⟩⟩
  · have hfa : f a ∈ J := hIJ (Ideal.mem_map_of_mem f ha)
    rw [← RingHom.id_apply (δ.dpow n (f a)), ← hδ.dpow_comp _ hfa, RingHom.id_apply,
      hγ.dpow_comp a ha]
  · exact ⟨by rw [Ideal.map_id], fun b _ ↦ rfl⟩

variable (δ f) in
/-- Every divided power structure `δ` is compatible along any `f` with the divided powers of the
zero ideal of `A`. -/
@[simp]
theorem isCompatibleWith_bot : δ.IsCompatibleWith (dividedPowersBot A) f :=
  (isCompatibleWith_iff_isDPMorphism (by rw [Ideal.map_bot]; exact bot_le)).mpr
    (IsDPMorphism.of_le_ker bot_le)

variable (δ f) in
/-- For the zero ideal of `A`, the structure `σ` witnessing compatibility has the operations of
`δ`. -/
@[simp]
theorem IsCompatibleWith.dividedPowers_dpow_bot :
    (isCompatibleWith_bot δ f).dividedPowers.dpow = δ.dpow :=
  (isCompatibleWith_bot δ f).dividedPowers_dpow_of_map_le (by rw [Ideal.map_bot]; exact bot_le)

section Ring

variable {A B : Type*} [CommSemiring A] [CommRing B] {I : Ideal A} {J : Ideal B}
  {δ : DividedPowers J} {γ : DividedPowers I} {f : A →+* B}

/-- `δ` is compatible with `γ` along `f` if and only if `γ` extends along `f` to a divided power
structure `γ'` on `I.map f` (that is, `f : (A, I, γ) → (B, I.map f, γ')` is a divided power
morphism) which agrees with `δ` on `I.map f ⊓ J`. -/
theorem isCompatibleWith_iff_exists_extension :
    δ.IsCompatibleWith γ f ↔ ∃ γ' : DividedPowers (I.map f),
      IsDPMorphism γ γ' f ∧ ∀ n, ∀ b ∈ I.map f ⊓ J, γ'.dpow n b = δ.dpow n b := by
  classical
  refine ⟨fun h ↦ ?_, fun ⟨γ', hγ', hagree⟩ ↦ ?_⟩
  · have hsub : IsSubDPIdeal h.dividedPowers (I.map f) :=
      isSubDPIdeal_map h.isDPMorphism_dividedPowers
    refine ⟨hsub.dividedPowers h.dividedPowers,
      (hsub.isDPMorphism_dividedPowers_iff _ le_rfl).mpr h.isDPMorphism_dividedPowers,
      fun n b hb ↦ ?_⟩
    rw [IsSubDPIdeal.dpow_eq_of_mem _ hsub hb.1, h.dividedPowers_dpow_of_mem n hb.2]
  · have hagree' : ∀ n, ∀ w ∈ J ⊓ I.map f, δ.dpow n w = γ'.dpow n w :=
      fun n w hw ↦ (hagree n w ⟨hw.2, hw.1⟩).symm
    have hθγ : IsDPMorphism γ (glue δ γ' hagree') f := by
      simpa using (isDPMorphism_glue_right hagree').comp _ hγ'
    exact ⟨glue δ γ' hagree', hθγ, isDPMorphism_glue_left hagree'⟩

/-- If `γ` extends along `f` to a divided power structure `γ'` on `I.map f` and
`I.map f ⊓ J = I.map f * J`, then every divided power structure `δ` on `J` is compatible with `γ`
along `f`. -/
theorem isCompatibleWith_of_inf_eq_mul (γ' : DividedPowers (I.map f)) (hγ' : IsDPMorphism γ γ' f)
    (hIJ : I.map f ⊓ J = I.map f * J) : δ.IsCompatibleWith γ f :=
  isCompatibleWith_iff_exists_extension.mpr ⟨γ', hγ', fun _ _ hb ↦ coincide_on_inf γ' δ hIJ hb⟩

end Ring

end DividedPowers
