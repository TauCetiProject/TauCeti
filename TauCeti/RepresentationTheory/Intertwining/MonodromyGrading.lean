/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RepresentationTheory.Intertwining
public import Mathlib.RingTheory.FiniteLength
public import TauCeti.LinearAlgebra.End.MonodromyFiltration.GradedPrimitive
public import TauCeti.RepresentationTheory.Character.Twist
import TauCeti.Algebra.Algebra.Basic
import TauCeti.LinearAlgebra.Projection.ProdEquiv
import TauCeti.RepresentationTheory.Intertwining.Cancellation

/-!
# Uniqueness of a monodromy operator with a given equivariant grading

Let `ρ` be a representation of a monoid `Γ` on a module of finite length over a commutative ring,
for instance a finite-dimensional vector space, `χ` a character of `Γ`, and `N` an endomorphism of
the space of `ρ` rescaled by the action, `ρ g * N = χ g • (N * ρ g)`. Suppose that the space has a
`Γ`-stable monodromy grading `G` for `N` (`Module.End.IsMonodromyGrading`): `N` lowers the degree by
two and `N ^ j` maps `G (c + j)` isomorphically onto `G (c - j)`. This file proves that `N` is then
determined by `ρ`, `χ` and `G` up to an automorphism of the representation `ρ`: two such
endomorphisms `N` and `N'` are conjugate under a `Γ`-equivariant automorphism.

The representation `ρ` need not be semisimple. Above the centre `N` identifies the twist of the
piece `G (c + r + 2)` by `χ` with a subrepresentation of `G (c + r)`, and the primitive part `P r`
is a stable complement of it; the same holds for `N'`, with the same twist. Krull–Schmidt
cancellation (`Representation.nonempty_prod_equiv_prod_iff`) shows that the primitive parts of `N`
and `N'` in each degree are isomorphic, and such isomorphisms glue along the strings of `N` and `N'`
(`Module.End.IsMonodromyGrading.glueEquiv`).

For a Weil–Deligne representation `(r, N)` and the weight decomposition of a geometric Frobenius
this is the uniqueness of the monodromy operator which makes `r` pure.

## Main results

* `Representation.exists_charTwist_prod_gradedPrimitivePart_equiv`: above the centre, a piece of a
  stable monodromy grading is the direct sum of the twist of the piece two degrees higher and the
  primitive part, as a representation.
* `Representation.exists_apply_eq_of_isMonodromyGrading`: a vector below the centre on which the
  group acts by scalars is the image under `N` of such a vector.
* `Representation.exists_equiv_apply_eq_of_isMonodromyGrading`: two endomorphisms rescaled by the
  same character, for which the same stable grading is a monodromy grading, are conjugate by an
  automorphism of the representation.

## References

* R. Taylor, T. Yoshida, *Compatibility of local and global Langlands correspondences*, J. Amer.
  Math. Soc. 20 (2007), Lemma 1.4 (4), where this is proved for the weight decomposition of a
  semisimple representation of the Weil group.
-/

public section

open Module Module.End

namespace Representation

variable {R Γ V : Type*} [CommRing R] [Monoid Γ] [AddCommGroup V] [Module R V]
  {ρ : Representation R Γ V} {χ : Γ →* Rˣ} {N N' : Module.End R V} {c c' : ℤ}
  {G : ℤ → Submodule R V}

/-- **The equivariant splitting of a piece above the centre.** Let `N` be an endomorphism of a
representation `ρ` rescaled by a character `χ`, `ρ g * N = χ g • (N * ρ g)`, with a `ρ`-stable
monodromy grading `G` centred at `c`. Then the piece `G (c + r)` is the direct sum of the twist by
`χ` of the piece `G (c + r + 2)`, embedded by `N`, and the primitive part in degree `c + r`. -/
theorem exists_charTwist_prod_gradedPrimitivePart_equiv
    (hN : ∀ g, ρ g * N = (χ g : R) • (N * ρ g)) (hρ : ∀ k g, G k ≤ (G k).comap (ρ g))
    (h : N.IsMonodromyGrading c G) (r : ℕ) :
    ∃ e : ((charTwist χ (ρ.subrepresentation (G (c + (r + 2 : ℕ))) (hρ _))).prod
      (ρ.subrepresentation (N.gradedPrimitivePart c G r)
        fun g ↦ gradedPrimitivePart_le_comap (hN g) (hρ _ g))).Equiv
          (ρ.subrepresentation (G (c + r)) (hρ _)),
      ∀ x, (e x : V) = N x.1 + x.2 := by
  let eN := LinearEquiv.ofBijective (N.submoduleMap (G (c + (r + 2 : ℕ))))
    ⟨LinearMap.submoduleMap_injective_of_injOn
        (by simpa using h.injOn_pow (r := r + 2) (a := 1) (by omega)),
      LinearMap.submoduleMap_surjective _ _⟩
  let L := ((eN.prodCongr (.refl R _)).trans
    (Submodule.prodEquivSupOfDisjoint _ _ (h.disjoint_map_gradedPrimitivePart r))).trans
      (.ofEq _ _ (h.map_sup_gradedPrimitivePart r))
  have hL (x : G (c + (r + 2 : ℕ)) × N.gradedPrimitivePart c G r) : (L x : V) = N x.1 + x.2 := by
    simp [L, eN]
  refine ⟨.mk L fun g ↦ LinearMap.ext fun x ↦ Subtype.ext ?_, hL⟩
  have hx := LinearMap.congr_fun (hN g) x.1
  simp only [mul_apply_eq_comp, LinearMap.smul_apply] at hx
  simp [hL, hx]

/-- **Lifting eigenvectors along a monodromy operator.** Let `N` be an endomorphism of a
representation `ρ` rescaled by a character `χ`, `ρ g * N = χ g • (N * ρ g)`, with a `ρ`-stable
monodromy grading `G` centred at `c`. Let `z` be a vector of `G (c - (j + 1))`, below the centre, on
which every `g` acts by a scalar `ψ g`. Then `z = N y` for a vector `y` of `G (c - (j + 1) + 2)` on
which every `g` acts by `(χ g)⁻¹ * ψ g`. The representation need not be semisimple. -/
theorem exists_apply_eq_of_isMonodromyGrading
    (hN : ∀ g, ρ g * N = (χ g : R) • (N * ρ g)) (hρ : ∀ k g, G k ≤ (G k).comap (ρ g))
    (h : N.IsMonodromyGrading c G) (j : ℕ) {ψ : Γ → R} {z : V} (hz : z ∈ G (c - (j + 1 : ℕ)))
    (hψ : ∀ g, ρ g z = ψ g • z) :
    ∃ y ∈ G (c - (j + 1 : ℕ) + 2), N y = z ∧ ∀ g, ρ g y = (((χ g)⁻¹ : Rˣ) * ψ g) • y := by
  -- The vector `z` is `N ^ (j + 1) x` for a unique `x` in `G (c + (j + 1))`, and `y = N ^ j x`.
  obtain ⟨x, hx, rfl⟩ := h.le_map_pow (j + 1) hz
  have hpow (g : Γ) (a : ℕ) : ρ g ((N ^ a) x) = (χ g : R) ^ a • (N ^ a) (ρ g x) := by
    simpa using LinearMap.congr_fun (TauCeti.mul_pow_of_mul_eq_smul_mul (hN g) a) x
  have hx' (g : Γ) : (χ g : R) ^ (j + 1) • ρ g x = ψ g • x := by
    refine h.injOn_pow le_rfl (Submodule.smul_mem _ _ (hρ _ g hx)) (Submodule.smul_mem _ _ hx) ?_
    rw [map_smul, map_smul, ← hpow, hψ]
  refine ⟨(N ^ j) x, ?_, ?_, fun g ↦ ?_⟩
  · convert map_pow_le_of_map_le h.map_le j _ (Submodule.mem_map_of_mem hx) using 2
    push_cast
    ring
  · rw [pow_succ', mul_apply_eq_comp]
  · have hψ' : ψ g • (N ^ j) x = (χ g : R) ^ (j + 1) • (N ^ j) (ρ g x) := by
      rw [← map_smul, ← hx', map_smul]
    rw [mul_smul, hψ', hpow, smul_smul, pow_succ', Units.inv_mul_cancel_left]

/-- **Uniqueness of the monodromy operator with a given equivariant grading.** Let `N` and `N'` be
endomorphisms of a representation `ρ` on a module of finite length, for instance a
finite-dimensional vector space, rescaled by the same character `χ`, `ρ g * N = χ g • (N * ρ g)`,
and let a `ρ`-stable grading `G` be a monodromy grading of both. Then `N` and `N'` are conjugate by
an automorphism of the representation `ρ`. No semisimplicity of `ρ` is assumed, and the centres are
not assumed to agree. -/
theorem exists_equiv_apply_eq_of_isMonodromyGrading (hV : IsFiniteLength R V)
    (hN : ∀ g, ρ g * N = (χ g : R) • (N * ρ g)) (hN' : ∀ g, ρ g * N' = (χ g : R) • (N' * ρ g))
    (hρ : ∀ k g, G k ≤ (G k).comap (ρ g)) (h : N.IsMonodromyGrading c G)
    (h' : N'.IsMonodromyGrading c' G) : ∃ e : ρ.Equiv ρ, ∀ x, e (N x) = N' (e x) := by
  obtain ⟨_, _⟩ := isFiniteLength_iff_isNoetherian_isArtinian.1 hV
  rcases subsingleton_or_nontrivial V with _ | _
  · exact ⟨.refl ρ, fun _ ↦ Subsingleton.elim _ _⟩
  obtain rfl := h.eq_of_isMonodromyGrading h'
  have hP {N : Module.End R V} (hN : ∀ g, ρ g * N = (χ g : R) • (N * ρ g)) (r : ℕ) (g : Γ) :=
    gradedPrimitivePart_le_comap (c := c) (r := r) (hN g) (hρ _ g)
  -- Cancel the twist of `G (c + r + 2)` to compare the primitive parts of `N` and `N'`.
  have hequiv (r : ℕ) : Nonempty ((ρ.subrepresentation _ (hP hN r)).Equiv
      (ρ.subrepresentation _ (hP hN' r))) := by
    obtain ⟨e, -⟩ := exists_charTwist_prod_gradedPrimitivePart_equiv hN hρ h r
    obtain ⟨e', -⟩ := exists_charTwist_prod_gradedPrimitivePart_equiv hN' hρ h' r
    exact (nonempty_prod_equiv_prod_iff _).1 ⟨e.trans e'.symm⟩
  let e (r : ℕ) := (hequiv r).some
  let E : V ≃ₗ[R] V := h.glueEquiv h' fun r ↦ (e r).toLinearEquiv
  -- The glued equivalence is equivariant, because it is so on the strings.
  refine ⟨Equiv.mk E fun g ↦ h.linearMap_ext fun r a x hx ↦ ?_, h.glueEquiv_map_end h' _⟩
  have hE {y : V} (hy : y ∈ N.gradedPrimitivePart c G r) :
      E ((N ^ a) y) = (N' ^ a) (e r ⟨y, hy⟩) :=
    h.glueEquiv_pow_apply h' _ r a ⟨y, hy⟩
  have he : (e r ⟨ρ g x, hP hN r g hx⟩ : V) = ρ g (e r ⟨x, hx⟩) :=
    congrArg Subtype.val (LinearMap.congr_fun ((e r).isIntertwining' g) ⟨x, hx⟩)
  have hpow := LinearMap.congr_fun (TauCeti.mul_pow_of_mul_eq_smul_mul (hN g) a) x
  have hpow' := LinearMap.congr_fun (TauCeti.mul_pow_of_mul_eq_smul_mul (hN' g) a) (e r ⟨x, hx⟩)
  simp only [mul_apply_eq_comp, LinearMap.smul_apply] at hpow hpow'
  simp only [LinearMap.comp_apply, LinearEquiv.coe_toLinearMap]
  rw [hpow, map_smul, hE hx, hE (hP hN r g hx), he, hpow']

end Representation
