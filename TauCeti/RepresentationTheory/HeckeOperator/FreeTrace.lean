/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.GroupTheory.DoubleCoset
public import TauCeti.RepresentationTheory.HeckeOperator.WeightedTrace

/-!
# The trace of a Hecke operator on equivariant functions, for a free action

Let `e : Γ →* G` be a group homomorphism, `K` a subgroup of `G`, and `D` a subset of `G` stable
under left multiplication by `e(Γ)` and right multiplication by `K`. Suppose that off `D` the group
`Γ` acts freely on the cosets `g K`, that is `g⁻¹ e(γ) g ∈ K` only for `γ = 1`, and that the
complement of `D` consists of finitely many double cosets `e(Γ) g K`. Let `x_c` be the chosen
representatives of these double cosets.

Every `g ∉ D` then lies in `e(γ) x_c K` for exactly one pair `(c, γ)`. So the functions `F : G → W`
that are equivariant for a representation `ρ` of `Γ` on `W`, vanish on `D` and are right
`K`-invariant form a finite-dimensional space when `W` is finite-dimensional, and by the weighted
trace formula (`Representation.trace_eq_sum_mul_finsum_mul_trace`), with all weights `1`, the Hecke
operator of a function `f` has trace `∑_c ∑_γ f(x_c⁻¹ e(γ) x_c) tr ρ(γ)`.

## Main definitions

* `Representation.ClassOff e K D`: the double cosets `e(Γ) g K` whose chosen representative is not
  in `D`.

## Main results

* `Representation.ClassOff.out_mk_mem_iff`: for stable `D`, the class of `g` is off `D` exactly when
  `g ∉ D`.
* `Representation.ClassOff.existsUnique_mem`: every `g ∉ D` lies in one `e(γ) x_c K`.
* `Representation.isNoetherian_of_finite_image_compl`: the space is noetherian when `W` is, without
  freeness.
* `Representation.trace_eq_finsum_classOff`: the trace formula.

## References

* https://github.com/leanprover-community/riemann-hypothesis at commit `bc0e48a9c6`, file
  `src/Lib/Shimura/TraceFormula/DefiniteTrace.lean` (`New.Variety.DefiniteClass`,
  `New.Variety.DefiniteClass.eq_and_eq_of_coset_eq`,
  `New.Variety.DefiniteClass.isSignedFrame_one_iff`,
  `New.Variety.finite_definiteForms_and_trace_eq_finsum_definiteClass`); Apache 2.0, Copyright 2026
  Anthropic, PBC, descended from https://github.com/lsernau/grh-lean. The source treats `GL_n(E)`
  in `GL_n(𝔸_f)` and the definite frames; the argument is given here for any `Γ → G`.
-/

public section

open Function Finset LinearMap

namespace Representation

variable {A G Γ W : Type*} [Group G] [Group Γ] {e : Γ →* G} {K : Subgroup G} {D : Set G}

variable (e K D) in
/-- The double cosets `e(Γ) g K` whose chosen representative does not lie in `D`. When `D` is stable
under `e(Γ)` on the left and `K` on the right, these are the double cosets in the complement of
`D`. -/
abbrev ClassOff : Type _ :=
  {c : DoubleCoset.Quotient (e.range : Set G) K // c.out ∉ D}

namespace ClassOff

/-- When `D` is stable under `e(Γ)` on the left and `K` on the right, the chosen representative of
the double coset of `g` lies in `D` exactly when `g` does. -/
theorem out_mk_mem_iff (hD : ∀ γ g, ∀ k ∈ K, e γ * g * k ∈ D ↔ g ∈ D) (g : G) :
    (DoubleCoset.mk e.range K g).out ∈ D ↔ g ∈ D := by
  obtain ⟨_, ⟨γ, rfl⟩, k, hk, h_out⟩ := DoubleCoset.mk_out_eq_mul e.range K g
  rw [h_out, hD γ g k hk]

/-- **Every `g ∉ D` lies in `e(γ) x_c K` for exactly one class `c` and one `γ`**, when `Γ` acts
freely on the cosets `g K` with `g ∉ D`. -/
theorem existsUnique_mem (hD : ∀ γ g, ∀ k ∈ K, e γ * g * k ∈ D ↔ g ∈ D)
    (h_free : ∀ g ∉ D, ∀ γ, g⁻¹ * e γ * g ∈ K → γ = 1) {g : G} (hg : g ∉ D) :
    ∃! p : ClassOff e K D × Γ, g⁻¹ * (e p.2 * p.1.val.out) ∈ K := by
  obtain ⟨_, ⟨γ, rfl⟩, k, hk, h_out⟩ := DoubleCoset.mk_out_eq_mul e.range K g
  have hc : (DoubleCoset.mk e.range K g).out ∉ D := (out_mk_mem_iff hD g).not.2 hg
  refine ⟨(⟨_, hc⟩, γ⁻¹), by simpa [h_out, mul_assoc] using hk, ?_⟩
  rintro ⟨⟨c, hcD⟩, δ⟩ (h : g⁻¹ * (e δ * c.out) ∈ K)
  -- `g` lies in the double coset `c`
  obtain rfl : c = DoubleCoset.mk e.range K g :=
    c.out_eq'.symm.trans ((DoubleCoset.eq ..).2
      ⟨e δ, ⟨δ, rfl⟩, _, inv_mem h, by simp [mul_assoc]⟩)
  -- `δ γ` fixes the coset of `g`
  have h_one : δ * γ = 1 := h_free g hg _ <| by
    simpa [h_out, mul_assoc] using mul_mem h (inv_mem hk)
  simp [eq_inv_of_mul_eq_one_left h_one]

/-- An element of `D` lies in no `e(γ) x_c K`. -/
theorem notMem_of_mem (hD : ∀ γ g, ∀ k ∈ K, e γ * g * k ∈ D ↔ g ∈ D) {g : G} (hg : g ∈ D)
    (c : ClassOff e K D) (γ : Γ) : g⁻¹ * (e γ * c.val.out) ∉ K := fun h ↦
  c.property <| by
    have := (hD γ⁻¹ g _ h).2 hg
    simpa [mul_assoc] using this

/-- There are finitely many classes off `D` if the complement of `D` meets finitely many double
cosets. -/
theorem finite (h : (DoubleCoset.mk e.range K '' Dᶜ).Finite) : Finite (ClassOff e K D) :=
  have h_sub : {c : DoubleCoset.Quotient (e.range : Set G) (K : Set G) | c.out ∉ D} ⊆
      DoubleCoset.mk e.range K '' Dᶜ := fun c hc ↦ ⟨c.out, hc, c.out_eq'⟩
  (h.subset h_sub).to_subtype

end ClassOff

/-- **Noetherian spaces of equivariant functions.** Let `ι : M → (G → W)` be injective with every
`ι ψ` equivariant along `e`, zero on `D` and right `K`-invariant. If the complement of `D` meets
finitely many double cosets `e(Γ) g K` and `W` is noetherian, then `M` is noetherian. -/
theorem isNoetherian_of_finite_image_compl {M : Type*} [CommRing A] [AddCommGroup W] [Module A W]
    {ρ : Representation A Γ W} [AddCommMonoid M] [Module A M] [IsNoetherian A W]
    (ι : M →ₗ[A] G → W) (hι_injective : Injective ι)
    (hι : ∀ ψ : M,
      ι ψ ∈ coindV e ρ ∧ (∀ g ∈ D, ι ψ g = 0) ∧ ∀ g, ∀ k ∈ K, ι ψ (g * k) = ι ψ g)
    (h_fin : (DoubleCoset.mk e.range K '' Dᶜ).Finite) : IsNoetherian A M := by
  have := h_fin.to_subtype
  -- every `g ∉ D` is `e(γ) x_c k` for the chosen representative `x_c` of its double coset `c`
  refine isNoetherian_of_forall_notMem_exists_mul_mem ι hι_injective hι
    (fun c : DoubleCoset.mk e.range K '' Dᶜ ↦ c.val.out) fun g hg ↦ ?_
  obtain ⟨_, ⟨γ, rfl⟩, k, hk, h_out⟩ := DoubleCoset.mk_out_eq_mul e.range K g
  exact ⟨⟨_, g, hg, rfl⟩, γ⁻¹, by simpa [h_out, mul_assoc] using hk⟩

section

variable {M : Type*} [Field A] [AddCommGroup W] [Module A W] {ρ : Representation A Γ W}
  [AddCommGroup M] [Module A M]

/-- The finite sets and the count used by the weighted trace formula, for a free action. -/
private theorem exists_finset_forall_mem_iff [Fintype (ClassOff e K D)]
    (hD : ∀ γ g, ∀ k ∈ K, e γ * g * k ∈ D ↔ g ∈ D)
    (h_free : ∀ g ∉ D, ∀ γ, g⁻¹ * e γ * g ∈ K → γ = 1) :
    ∃ S : ClassOff e K D → G → Finset Γ,
      (∀ c g γ, γ ∈ S c g ↔ g⁻¹ * (e γ * c.val.out) ∈ K) ∧ (∀ g ∈ D, ∀ c, S c g = ∅) ∧
        ∀ g ∉ D, ∑ c, (1 : A) * #(S c g) = 1 := by
  classical
  have h_fin (c : ClassOff e K D) (g : G) : {γ | g⁻¹ * (e γ * c.val.out) ∈ K}.Finite := by
    refine Set.Subsingleton.finite fun γ hγ δ hδ ↦ ?_
    by_cases hg : g ∈ D
    · exact absurd hγ (ClassOff.notMem_of_mem hD hg c γ)
    · exact congrArg Prod.snd ((ClassOff.existsUnique_mem hD h_free hg).unique
        (y₁ := (c, γ)) (y₂ := (c, δ)) hγ hδ)
  refine ⟨fun c g ↦ (h_fin c g).toFinset, fun c g γ ↦ by simp, fun g hg c ↦ ?_, fun g hg ↦ ?_⟩
  · exact Finset.eq_empty_of_forall_notMem fun γ hγ ↦
      ClassOff.notMem_of_mem hD hg c γ (by simpa using hγ)
  · obtain ⟨⟨c, γ⟩, hγ, h_unique⟩ := ClassOff.existsUnique_mem hD h_free hg
    simp only [one_mul]
    rw [Finset.sum_eq_single c, Finset.card_eq_one.2 ⟨γ, ?_⟩, Nat.cast_one]
    · ext δ
      simp only [Set.Finite.mem_toFinset, Set.mem_ofPred_eq, Finset.mem_singleton]
      exact ⟨fun h ↦ congrArg Prod.snd (h_unique (c, δ) h), fun h ↦ h ▸ hγ⟩
    · intro c' _ hne
      rw [Finset.card_eq_zero.2, Nat.cast_zero]
      refine Finset.eq_empty_of_forall_notMem fun δ hδ ↦ hne ?_
      exact congrArg Prod.fst (h_unique (c', δ) (by simpa using hδ))
    · simp

/-- **Trace formula for a free action.** Let `ι` identify `M` with the `F : G → W` that are
equivariant along `e`, zero on `D` and right `K`-invariant, with `W` finite-dimensional. Suppose
that `Γ` acts freely on the cosets `g K` with `g ∉ D` and that the complement of `D` meets finitely
many double cosets. If `f : G → A` is right `K`-invariant and supported on finitely many cosets and
`T` acts by `(T ψ)(x) = ∑_{q ∈ G ⧸ K} f q · ψ (x q)`, then
`tr T = ∑_c ∑_γ f(x_c⁻¹ e(γ) x_c) tr ρ(γ)`, summed over the classes `c` off `D` and `γ ∈ Γ`. -/
theorem trace_eq_finsum_classOff [Module.Finite A W] (ι : M →ₗ[A] G → W)
    (hι_injective : Injective ι)
    (hι_range : ∀ F : G → W, F ∈ range ι ↔
      F ∈ coindV e ρ ∧ (∀ g ∈ D, F g = 0) ∧ ∀ g, ∀ k ∈ K, F (g * k) = F g)
    (hD : ∀ γ g, ∀ k ∈ K, e γ * g * k ∈ D ↔ g ∈ D)
    (h_free : ∀ g ∉ D, ∀ γ, g⁻¹ * e γ * g ∈ K → γ = 1)
    (h_fin : (DoubleCoset.mk e.range K '' Dᶜ).Finite) {f : G → A}
    (hf : ∀ g, ∀ k ∈ K, f (g * k) = f g)
    (hf_fin : (support fun q : G ⧸ K ↦ f q.out).Finite) {T : Module.End A M}
    (hT : ∀ (ψ : M) (x : G), ι (T ψ) x = ∑ᶠ q : G ⧸ K, f q.out • ι ψ (x * q.out)) :
    trace A M T =
      ∑ᶠ (c : ClassOff e K D) (γ : Γ), f (c.val.out⁻¹ * e γ * c.val.out) * trace A W (ρ γ) := by
  have := ClassOff.finite h_fin
  have := Fintype.ofFinite (ClassOff e K D)
  obtain ⟨S, h_mem_S, h_empty, h_count⟩ := exists_finset_forall_mem_iff (A := A) hD h_free
  have h := trace_eq_sum_mul_finsum_mul_trace ι hι_injective hι_range (fun c ↦ c.val.out)
    (fun _ ↦ 1) S h_mem_S h_empty h_count (MulEquiv.refl G) (by ext; simp) (s := 1) hf hf_fin
    (T := T) (by simpa using hT)
  simpa [finsum_eq_sum_of_fintype] using h

end

end Representation
