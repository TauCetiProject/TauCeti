/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RepresentationTheory.Basic
public import TauCeti.RepresentationTheory.Induction.ClassFunction

/-!
# Subgroup eigenvectors from induced class-function sums

Let `G` be a finite group, `S ≤ G` a subgroup, and `ρ` an `R`-linear representation of `G` on an
`R`-module `V` over a commutative semiring `R`. For any function `f : S → R` and vector `x : V`,
reindexing the defining coset sum of `Subgroup.indClassFun S f` decomposes the group-algebra action
of `S.indClassFun f` on `x` into translated `S`-coset sums:

`∑ g : G, S.indClassFun f g • ρ g x =`
`  ∑ t : G ⧸ S, ρ (Quotient.out t) (∑ p : S, f p • ρ (p * (Quotient.out t)⁻¹) x)`.

More generally, when `φ : H →* G` is a group homomorphism with a section `s : G → H` and `x` is
fixed by `φ.ker` (for instance `GL_n(𝒪) → GL_n(k)` with `x` fixed by the principal congruence
subgroup), the same decomposition holds with `ρ (s ·) x`. Consequently, whenever `ψ : S →* Rˣ` is a
linear character of `S` and `∑ g : G, S.indClassFun (fun p ↦ (ψ p⁻¹ : R)) g • ρ (s g) x ≠ 0`,
some coset sum `y = ∑ p : S, (ψ p⁻¹ : R) • ρ (s (p * g₀)) x` is a nonzero vector in the cyclic
span of `x` on which `S.comap φ` acts by `ψ ∘ φ`.

## Main results

* `Representation.apply_apply_section`: moving `ρ h` through `ρ (s g) x` when `s` is a section of
  `φ : H →* G` and `x` is fixed by `φ.ker`.
* `Representation.sum_indClassFun_smul_apply_section`: coset-sum decomposition of
  `∑ g : G, S.indClassFun f g • ρ (s g) x` for a `φ.ker`-fixed vector `x` and section `s` of
  `φ : H →* G`.
* `Representation.sum_indClassFun_smul_apply`: specialization to `H = G`, `φ = id`, `s = id`.
* `Representation.apply_sum_inv_smul_section`, `Representation.apply_sum_inv_smul`: a coset sum
  weighted by `ψ p⁻¹` for `ψ : S →* Rˣ` is a `(S.comap φ)`-eigenvector (respectively
  `S`-eigenvector) with eigencharacter `ψ ∘ φ` (respectively `ψ`).
* `Representation.exists_mem_span_ne_zero_of_sum_indClassFun_ne_zero_section`,
  `Representation.exists_mem_span_ne_zero_of_sum_indClassFun_ne_zero`: nonvanishing of the
  induced-character sum produces a nonzero eigenvector in `Submodule.span R (Set.range (ρ · x))`.

## Provenance

* Adapted from `New.exists_reindexGL_apply_eq_smul_of_finsum_ne_zero` in
  `src/Lib/LocalGL/Iwahori/SortedExponents.lean` of grh-lean
  (https://github.com/lsernau/grh-lean, Apache 2.0, Copyright 2026 Anthropic PBC), generalized from
  `GL_n(𝒪) → GL_n(k)` and parabolic determinant characters over `ℂ` to an arbitrary group
  homomorphism `φ : H →* G` with section, subgroup `S ≤ G`, linear character `ψ : S →* Rˣ`, and
  commutative semiring `R`.
-/

public section

namespace Representation

variable {R G H V : Type*} [CommSemiring R] [Group G] [Group H] [AddCommMonoid V] [Module R V]

/-- **Group action through a section on a kernel-fixed vector.**
If `φ : H →* G` has section `s : G → H` and `x : V` is fixed by `φ.ker`, then
`ρ h (ρ (s g) x) = ρ (s (φ h * g)) x` for all `h : H` and `g : G`. -/
theorem apply_apply_section (φ : H →* G) {s : G → H} (hs : ∀ g : G, φ (s g) = g)
    (ρ : Representation R H V) {x : V} (hx : ∀ k ∈ φ.ker, ρ k x = x) (h : H) (g : G) :
    ρ h (ρ (s g) x) = ρ (s (φ h * g)) x := by
  have hmem : (s (φ h * g))⁻¹ * (h * s g) ∈ φ.ker := by
    simp [MonoidHom.mem_ker, hs]
  have hfix := congrArg (ρ (s (φ h * g))) (hx _ hmem)
  simpa [← mul_apply_eq_comp, ← map_mul, mul_assoc] using hfix

/-- **Coset-sum decomposition of an induced class-function action along a section.**
If `φ : H →* G` has section `s : G → H` and `x : V` is fixed by `φ.ker`, then acting on `x` by
`∑ g : G, S.indClassFun f g • ρ (s g)` decomposes over coset representatives `Quotient.out t` into
translated `S`-coset sums. -/
theorem sum_indClassFun_smul_apply_section [Fintype G] {S : Subgroup G} [Fintype S]
    [Fintype (G ⧸ S)] (φ : H →* G) {s : G → H} (hs : ∀ g : G, φ (s g) = g)
    (ρ : Representation R H V) {x : V} (hx : ∀ k ∈ φ.ker, ρ k x = x) (f : S → R) :
    ∑ g : G, S.indClassFun f g • ρ (s g) x =
      ∑ t : G ⧸ S, ρ (s (Quotient.out t)) (∑ p : S, f p • ρ (s (p * (Quotient.out t)⁻¹)) x) := by
  classical
  simp_rw [Subgroup.indClassFun_apply, Finset.sum_smul]
  rw [Finset.sum_comm]
  -- Align the `Fintype.ofFinite (G ⧸ S)` instance from `indClassFun_apply` with `[Fintype _]`.
  refine Finset.sum_congr (by congr 1; exact Subsingleton.elim _ _) fun t _ ↦ ?_
  rw [map_sum]
  simp only [dite_smul, zero_smul]
  rw [← Finset.sum_filter_of_ne (p := fun g ↦ (Quotient.out t)⁻¹ * g * Quotient.out t ∈ S)
    fun g _ h ↦ by by_contra hg; exact h (by simp [hg])]
  refine (Finset.sum_bij (fun p (_ : p ∈ (Finset.univ : Finset S)) ↦
      Quotient.out t * (p : G) * (Quotient.out t)⁻¹)
    (fun p _ ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simp [mul_assoc]⟩)
    (fun p₁ _ p₂ _ h ↦ Subtype.ext (by simpa [mul_assoc] using h))
    (fun g hg ↦ ⟨⟨(Quotient.out t)⁻¹ * g * Quotient.out t, (Finset.mem_filter.mp hg).right⟩,
      Finset.mem_univ _, by group⟩)
    (fun p _ ↦ ?_)).symm
  simp [map_smul, apply_apply_section φ hs ρ hx, hs, mul_assoc]

/-- **Coset-sum decomposition of an induced class-function action.**
Specialization of `sum_indClassFun_smul_apply_section` to `H = G`, `φ = id`, `s = id`. -/
theorem sum_indClassFun_smul_apply [Fintype G] {S : Subgroup G} [Fintype S] [Fintype (G ⧸ S)]
    (ρ : Representation R G V) (f : S → R) (x : V) :
    ∑ g : G, S.indClassFun f g • ρ g x =
      ∑ t : G ⧸ S, ρ (Quotient.out t) (∑ p : S, f p • ρ (p * (Quotient.out t)⁻¹) x) :=
  sum_indClassFun_smul_apply_section (MonoidHom.id G) (fun _ ↦ rfl) ρ
    (fun _ hk ↦ by rw [MonoidHom.mem_ker, MonoidHom.id_apply] at hk; simp [hk]) f

/-- **Subgroup eigenvector property of a character-weighted coset sum along a section.**
For a linear character `ψ : S →* Rˣ`, a section `s` of `φ : H →* G`, and a `φ.ker`-fixed vector `x`,
every `h ∈ S.comap φ` acts on `∑ p : S, (ψ p⁻¹ : R) • ρ (s (p * g₀)) x` by `ψ ⟨φ h, hh⟩`. -/
theorem apply_sum_inv_smul_section {S : Subgroup G} [Fintype S] (φ : H →* G) {s : G → H}
    (hs : ∀ g : G, φ (s g) = g) (ρ : Representation R H V) {x : V}
    (hx : ∀ k ∈ φ.ker, ρ k x = x) (ψ : S →* Rˣ) (g₀ : G) {h : H} (hh : h ∈ S.comap φ) :
    ρ h (∑ p : S, (ψ p⁻¹ : R) • ρ (s (p * g₀)) x) =
      (ψ ⟨φ h, hh⟩ : R) • ∑ p : S, (ψ p⁻¹ : R) • ρ (s (p * g₀)) x := by
  rw [map_sum, Finset.smul_sum]
  refine (Fintype.sum_equiv (Equiv.mulLeft (⟨φ h, hh⟩ : S)⁻¹) _ _ fun p ↦ ?_).symm
  simp [map_smul, apply_apply_section φ hs ρ hx, smul_smul, ← Units.val_mul, mul_comm, ← mul_assoc]

/-- **Subgroup eigenvector property of a character-weighted coset sum.**
For a linear character `ψ : S →* Rˣ` of a finite subgroup `S ≤ G`, every `q : S` acts on
`∑ p : S, (ψ p⁻¹ : R) • ρ (p * g₀) x` by `ψ q`. -/
theorem apply_sum_inv_smul {S : Subgroup G} [Fintype S] (ρ : Representation R G V)
    (ψ : S →* Rˣ) (g₀ : G) (x : V) (q : S) :
    ρ q (∑ p : S, (ψ p⁻¹ : R) • ρ (p * g₀) x) =
      (ψ q : R) • ∑ p : S, (ψ p⁻¹ : R) • ρ (p * g₀) x :=
  apply_sum_inv_smul_section (MonoidHom.id G) (fun _ ↦ rfl) ρ
    (fun _ hk ↦ by rw [MonoidHom.mem_ker, MonoidHom.id_apply] at hk; simp [hk]) ψ g₀ q.property

/-- **Extracting a lifted subgroup eigenvector from a nonzero induced-character sum.**
If `φ : H →* G` has section `s`, `x` is fixed by `φ.ker`, and
`∑ g : G, S.indClassFun (fun p ↦ (ψ p⁻¹ : R)) g • ρ (s g) x ≠ 0`, then the cyclic `H`-span of
`x` contains a nonzero vector on which `S.comap φ` acts by `ψ ∘ φ`. -/
theorem exists_mem_span_ne_zero_of_sum_indClassFun_ne_zero_section [Fintype G] {S : Subgroup G}
    (φ : H →* G) {s : G → H} (hs : ∀ g : G, φ (s g) = g) (ρ : Representation R H V) {x : V}
    (hx : ∀ k ∈ φ.ker, ρ k x = x) (ψ : S →* Rˣ)
    (hne : ∑ g : G, S.indClassFun (fun p ↦ (ψ p⁻¹ : R)) g • ρ (s g) x ≠ 0) :
    ∃ y ∈ Submodule.span R (Set.range fun h : H ↦ ρ h x), y ≠ 0 ∧
      ∀ (h : H) (hh : h ∈ S.comap φ), ρ h y = (ψ ⟨φ h, hh⟩ : R) • y := by
  classical
  have hdecomp := sum_indClassFun_smul_apply_section φ hs ρ hx (fun p : S ↦ (ψ p⁻¹ : R))
  rw [hdecomp] at hne
  obtain ⟨t, -, ht⟩ := Finset.exists_ne_zero_of_sum_ne_zero hne
  refine ⟨∑ p : S, (ψ p⁻¹ : R) • ρ (s (p * (Quotient.out t)⁻¹)) x,
    Submodule.sum_mem _ fun p _ ↦ Submodule.smul_mem _ _ (Submodule.subset_span ⟨_, rfl⟩),
    fun hy ↦ ht (by rw [hy, map_zero]),
    fun h hh ↦ apply_sum_inv_smul_section φ hs ρ hx ψ (Quotient.out t)⁻¹ hh⟩

/-- **Extracting a subgroup eigenvector from a nonzero induced-character sum.**
If `∑ g : G, S.indClassFun (fun p ↦ (ψ p⁻¹ : R)) g • ρ g x ≠ 0` for a linear character
`ψ : S →* Rˣ` of a subgroup `S ≤ G`, then the cyclic `G`-span of `x` contains a nonzero
`S`-eigenvector with eigencharacter `ψ`. -/
theorem exists_mem_span_ne_zero_of_sum_indClassFun_ne_zero [Fintype G] {S : Subgroup G}
    (ρ : Representation R G V) {x : V} (ψ : S →* Rˣ)
    (hne : ∑ g : G, S.indClassFun (fun p ↦ (ψ p⁻¹ : R)) g • ρ g x ≠ 0) :
    ∃ y ∈ Submodule.span R (Set.range fun g : G ↦ ρ g x), y ≠ 0 ∧
      ∀ p : S, ρ p y = (ψ p : R) • y := by
  obtain ⟨y, hy, hy_ne, heig⟩ :=
    exists_mem_span_ne_zero_of_sum_indClassFun_ne_zero_section (MonoidHom.id G) (fun _ ↦ rfl) ρ
      (fun _ hk ↦ by rw [MonoidHom.mem_ker, MonoidHom.id_apply] at hk; simp [hk]) ψ hne
  exact ⟨y, hy, hy_ne, fun p ↦ heig p p.property⟩

end Representation
