/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RepresentationTheory.Intertwining
public import Mathlib.RingTheory.FiniteLength
public import TauCeti.LinearAlgebra.End.MonodromyFiltration.Grading
import TauCeti.LinearAlgebra.End.MonodromyFiltration.GradedPrimitive
import TauCeti.RepresentationTheory.Character.Twist
import TauCeti.RepresentationTheory.Intertwining.Cancellation

/-!
# Uniqueness of a monodromy operator with a given equivariant grading

Let `ρ` be a representation of a monoid `Γ` on a module of finite length over a commutative ring,
for instance a finite-dimensional vector space, `χ` a character of `Γ`, and `N` an endomorphism of
the space of `ρ` rescaled by the action, `ρ g ∘ N = χ g • N ∘ ρ g`. Suppose that the space has a
`Γ`-stable monodromy grading `G` for `N` (`Module.End.IsMonodromyGrading`): `N` lowers the degree by
two and `N ^ j` maps `G (c + j)` isomorphically onto `G (c - j)`. This file proves that `N` is then
determined by `ρ`, `χ` and `G` up to an automorphism of the representation `ρ`: two such
endomorphisms `N` and `N'` are conjugate under a `Γ`-equivariant automorphism.

The representation `ρ` need not be semisimple. Above the centre `N` identifies the twist of the
piece `G (c + r + 2)` by `χ` with a subrepresentation of `G (c + r)`, and the primitive part `P r`
is a stable complement of it; the same holds for `N'`, with the same twist. Krull–Schmidt
cancellation (`Representation.nonempty_prod_equiv_prod_iff`) shows that the primitive parts of `N`
and `N'` in each degree are isomorphic, and such isomorphisms glue along the strings of `N` and `N'`
(`Module.End.IsMonodromyGrading.congr`).

For a Weil–Deligne representation `(r, N)` and the weight decomposition of a geometric Frobenius
this is the uniqueness of the monodromy operator which makes `r` pure.

## Main results

* `Representation.exists_equiv_apply_eq_of_isMonodromyGrading`: two endomorphisms rescaled by the
  same character, for which the same stable grading is a monodromy grading with the same centre, are
  conjugate by an automorphism of the representation.

## References

* R. Taylor, T. Yoshida, *Compatibility of local and global Langlands correspondences*, J. Amer.
  Math. Soc. 20 (2007), Lemma 1.4 (4), where this is proved for the weight decomposition of a
  semisimple representation of the Weil group.
-/

public section

open Module Module.End

namespace Representation

variable {R Γ V : Type*} [CommRing R] [Monoid Γ] [AddCommGroup V] [Module R V]
  {ρ : Representation R Γ V} {χ : Γ →* Rˣ} {N N' : Module.End R V} {c : ℤ} {G : ℤ → Submodule R V}

/-- An endomorphism rescaled by a character `χ` has powers rescaled by the powers of `χ`. -/
private theorem apply_pow_apply (hN : ∀ g, ρ g ∘ₗ N = (χ g : R) • N ∘ₗ ρ g) (g : Γ) (a : ℕ)
    (x : V) :
    ρ g ((N ^ a) x) = (χ g : R) ^ a • (N ^ a) (ρ g x) := by
  induction a with
  | zero => simp
  | succ a ih =>
    have h := LinearMap.congr_fun (hN g) ((N ^ a) x)
    simp only [LinearMap.comp_apply, LinearMap.smul_apply] at h
    rw [pow_succ', mul_apply_eq_comp, h, ih, map_smul, smul_smul, mul_apply_eq_comp, pow_succ']

/-- The primitive parts of a stable grading are stable. -/
private theorem gradedPrimitivePart_le_comap (hN : ∀ g, ρ g ∘ₗ N = (χ g : R) • N ∘ₗ ρ g)
    (hρ : ∀ k g, G k ≤ (G k).comap (ρ g)) (r : ℕ) (g : Γ) :
    N.gradedPrimitivePart c G r ≤ (N.gradedPrimitivePart c G r).comap (ρ g) := by
  intro x hx
  rw [mem_gradedPrimitivePart] at hx
  rw [Submodule.mem_comap, mem_gradedPrimitivePart]
  refine ⟨hρ _ g hx.1, ?_⟩
  have h := apply_pow_apply hN g (r + 1) x
  rw [hx.2, map_zero, eq_comm] at h
  exact ((χ g).isUnit.pow _).smul_eq_zero.1 h

/-- Above the centre, a piece of a stable monodromy grading is the direct sum of the twist of the
piece two degrees higher, embedded by `N`, and the primitive part. -/
private theorem nonempty_prod_equiv (hN : ∀ g, ρ g ∘ₗ N = (χ g : R) • N ∘ₗ ρ g)
    (hρ : ∀ k g, G k ≤ (G k).comap (ρ g)) (h : N.IsMonodromyGrading c G) (r : ℕ) :
    Nonempty (((charTwist χ (ρ.subrepresentation _ (hρ (c + (r + 2 : ℕ))))).prod
      (ρ.subrepresentation _ (gradedPrimitivePart_le_comap (c := c) hN hρ r))).Equiv
        (ρ.subrepresentation _ (hρ (c + r)))) := by
  have hsup := h.map_sup_gradedPrimitivePart r
  have hmem (x : G (c + (r + 2 : ℕ)) × N.gradedPrimitivePart c G r) :
      ((N.domRestrict _).coprod (Submodule.subtype _)) x ∈ G (c + r) := by
    rw [← hsup]
    exact Submodule.add_mem_sup (Submodule.mem_map_of_mem x.1.property) x.2.property
  let f : IntertwiningMap ((charTwist χ (ρ.subrepresentation _ (hρ (c + (r + 2 : ℕ))))).prod
      (ρ.subrepresentation _ (gradedPrimitivePart_le_comap (c := c) hN hρ r)))
        (ρ.subrepresentation _ (hρ (c + r))) :=
    ⟨((N.domRestrict _).coprod (Submodule.subtype _)).codRestrict _ hmem, fun g ↦ by
      refine LinearMap.ext fun x ↦ Subtype.ext ?_
      have hx := LinearMap.congr_fun (hN g) x.1
      simp only [LinearMap.comp_apply, LinearMap.smul_apply] at hx
      simp [hx]⟩
  refine ⟨f.ofBijective ⟨(injective_iff_map_eq_zero _).2 fun x hx ↦ ?_, fun y ↦ ?_⟩⟩
  · have hx' : N x.1 + x.2 = 0 := congrArg Subtype.val hx
    have hN0 : N x.1 = 0 := Submodule.disjoint_def.1 (h.disjoint_map_gradedPrimitivePart r) _
      (Submodule.mem_map_of_mem x.1.property)
      (eq_neg_of_add_eq_zero_left hx' ▸ neg_mem x.2.property)
    refine Prod.ext (Subtype.ext ?_) (Subtype.ext ?_)
    · exact h.eq_zero_of_pow_apply_eq_zero (a := 1) (by omega) x.1.property (by simpa using hN0)
    · simpa [hN0] using hx'
  · obtain ⟨_, ⟨z, hz, rfl⟩, p, hp, hzp⟩ := Submodule.mem_sup.1 (hsup.ge y.property)
    exact ⟨(⟨z, hz⟩, ⟨p, hp⟩), Subtype.ext hzp⟩

/-- **Uniqueness of the monodromy operator with a given equivariant grading.** Let `N` and `N'` be
endomorphisms of a representation `ρ` on a module of finite length, for instance a
finite-dimensional vector space, rescaled by the same character `χ`, `ρ g ∘ N = χ g • N ∘ ρ g`, and
let a `ρ`-stable grading `G` be a monodromy grading of both, with the same centre. Then `N` and `N'`
are conjugate by an automorphism of the representation `ρ`. No semisimplicity of `ρ` is assumed. -/
theorem exists_equiv_apply_eq_of_isMonodromyGrading (hV : IsFiniteLength R V)
    (hN : ∀ g, ρ g ∘ₗ N = (χ g : R) • N ∘ₗ ρ g) (hN' : ∀ g, ρ g ∘ₗ N' = (χ g : R) • N' ∘ₗ ρ g)
    (hρ : ∀ k g, G k ≤ (G k).comap (ρ g)) (h : N.IsMonodromyGrading c G)
    (h' : N'.IsMonodromyGrading c G) : ∃ e : ρ.Equiv ρ, ∀ x, e (N x) = N' (e x) := by
  obtain ⟨_, _⟩ := isFiniteLength_iff_isNoetherian_isArtinian.1 hV
  -- Cancel the twist of `G (c + r + 2)` to compare the primitive parts of `N` and `N'`.
  have hP (r : ℕ) : Nonempty ((ρ.subrepresentation _
      (gradedPrimitivePart_le_comap (c := c) hN hρ r)).Equiv
        (ρ.subrepresentation _ (gradedPrimitivePart_le_comap (c := c) hN' hρ r))) := by
    obtain ⟨e⟩ := nonempty_prod_equiv hN hρ h r
    obtain ⟨e'⟩ := nonempty_prod_equiv hN' hρ h' r
    exact (nonempty_prod_equiv_prod_iff _).1 ⟨e.trans e'.symm⟩
  let e (r : ℕ) := (hP r).some
  let E : V ≃ₗ[R] V := h.congr h' fun r ↦ (e r).toLinearEquiv
  -- The glued equivalence is equivariant, because it is so on the strings.
  refine ⟨Equiv.mk E fun g ↦ h.linearMap_ext fun r a x hx ↦ ?_, h.congr_apply_apply h' _⟩
  have hgx := gradedPrimitivePart_le_comap hN hρ r g hx
  have hE (a : ℕ) (y : N.gradedPrimitivePart c G r) : E ((N ^ a) y) = (N' ^ a) (e r y) :=
    h.congr_pow_apply h' _ r a y
  have he : (e r ⟨ρ g x, hgx⟩ : V) = ρ g (e r ⟨x, hx⟩) :=
    congrArg Subtype.val (LinearMap.congr_fun ((e r).isIntertwining' g) ⟨x, hx⟩)
  simp only [LinearMap.comp_apply, LinearEquiv.coe_toLinearMap]
  rw [apply_pow_apply hN, map_smul, hE a ⟨x, hx⟩, hE a ⟨ρ g x, hgx⟩, he, apply_pow_apply hN']

end Representation
