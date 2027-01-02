/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.Quotient.Bilinear
public import TauCeti.RepresentationTheory.Homological.GroupCohomology.SurfaceGroup
import Mathlib.LinearAlgebra.Matrix.BilinearForm
import TauCeti.LinearAlgebra.SesquilinearForm.Basic

/-!
# The cup product pairing on the first cohomology of a closed surface group

Let `π = S⁺(g, 0) = ⟨a₁, b₁, …, a_g, b_g | r⟩`, `r = [a₁, b₁] ⋯ [a_g, b_g]` with
`[a, b] = a⁻¹ b⁻¹ a b`, be the fundamental group of the closed orientable surface of genus `g`
(`TauCeti.SurfaceGroup.Orientable g 0`), let `ρ` be a representation of `π` on a module `V` over
a commutative ring `k`, and let `B` be a `π`-invariant bilinear form on `V`. Pairing two
one-cocycles `u`, `u'` through `B` and evaluating the cup product on the fundamental class of the
surface gives a bilinear form on `H¹(π, V)`, which for the adjoint representation of a surface group
representation into a compact Lie group is Goldman's symplectic form on the tangent space of the
moduli space of flat connections. This file constructs it and proves Poincaré duality in degree
one: when `k` is a field, `V` is finite-dimensional and `B` is nondegenerate, the pairing is
nondegenerate; and over any commutative ring in which doubling is injective, it is alternating
when `B` is symmetric.

## The formula

The fundamental class of the one-relator presentation is the bar two-chain that runs through the
letters `y₁ ⋯ y₄g` of the relator: a letter `x` read at the prefix `p` contributes `[p | x]`, and
a letter `x⁻¹` read at the prefix `p`, ending at `p x⁻¹`, contributes `-[p x⁻¹ | x]`. Evaluating
the cup product `(u ∪ u')(p, x) = B (u p) (ρ p (u' x))` on it, the `i`-th handle
`a⁻¹ b⁻¹ a b`, read after the product `q` of the earlier handles, contributes

`B (u p₂) (ρ p₂ (u' a)) - B (u p₁) (ρ p₁ (u' a)) + B (u p₃) (ρ p₃ (u' b)) - B (u p₂) (ρ p₂ (u' b))`

with `p₁ = q a⁻¹`, `p₂ = q a⁻¹ b⁻¹` and `p₃ = q a⁻¹ b⁻¹ a`. The formula makes sense for every
tuple `v` of values at the generators, the cocycle `u` being replaced by the free cocycle
`Representation.freeCocycle` of `v` on the free group (`Representation.orientableCupPairing`).
For tuples it satisfies, for `B` invariant, writing `ω'` for the pairing built from
`B.flip`:

* `ω(v, v') + ω'(v', v) = B (c_v(r)) (c_{v'}(r))`, where `c_v(r)` is the Fox map of the relator
  (`Representation.orientableCupPairing_add_swap`): the cup product is graded commutative up to
  the coboundary of `w ↦ B (c_v w) (c_{v'} w)`;
* `ω(δY, v) = -B Y (c_v(r))` for the tuple `δY = (ρ x Y - Y)ₓ` of a coboundary
  (`Representation.orientableCupPairing_coboundary`);
* `ω` is nondegenerate on `V^{2g}` when `B` is
  (`Representation.nondegenerate_orientableCupPairing`): reading off the coefficients of the
  values at `a_i` and `b_i` one handle at a time, a tuple pairing to zero with everything
  vanishes;
* a handle along which `b_(g+1)` acts trivially, and on which both tuples vanish at `b_(g+1)`,
  contributes nothing (`Representation.orientableCupPairing_comp_castSucc`): the pairing on
  `S⁺(g + 1, 0)` is then the pairing on `S⁺(g, 0)` of the restricted tuples.

On cocycles of `π` the Fox map of the relator vanishes, so the restricted pairing
(`Representation.orientableCocyclesPairing`) satisfies `ω(f', f) = -ω'(f, f')`, is skew-symmetric
when `B` is symmetric, and kills coboundaries on both sides. By
nondegeneracy, the annihilator of the cocycles in `V^{2g}` has dimension
`2g dim V - dim Z¹ = dim V - dim V^π = dim B¹`, so it is exactly the space of coboundaries: a
cocycle pairing to zero with every cocycle is a coboundary
(`Representation.forall_orientableCocyclesPairing_eq_zero_iff`). The pairing therefore descends
to a bilinear form `Representation.orientableH1Pairing` on `H¹(π, V)`, nondegenerate, and, for
`B` symmetric, alternating when doubling is injective on `k`.

## Main definitions

* `TauCeti.SurfaceGroup.handlePrefix g n`: the product of the first `n` handles of the relator.
* `Representation.orientableCupPairing ρ B`: the cup product pairing on tuples of values at the
  generators of `S⁺(g, 0)`.
* `Representation.orientableCocyclesPairing ρ B`: its restriction to `Z¹(S⁺(g, 0), V)`.
* `Representation.orientableH1Pairing ρ B hB`: the induced form on `H¹(S⁺(g, 0), V)`.

## Main results

* `Representation.nondegenerate_orientableCupPairing`: the pairing on tuples is nondegenerate.
* `Representation.orientableCupPairing_comp_castSucc`: the pairing is unchanged by adding a
  handle whose second generator acts trivially and carries no values.
* `Representation.forall_orientableCocyclesPairing_eq_zero_iff`: the radical of the pairing on
  cocycles is the space of coboundaries.
* `Representation.nondegenerate_orientableH1Pairing`: **Poincaré duality in degree one**, the
  pairing on `H¹` is nondegenerate.
* `Representation.isAlt_orientableH1Pairing`: for `B` symmetric and doubling injective on `k`,
  the pairing on `H¹` is alternating; together with
  `Representation.nondegenerate_orientableH1Pairing` (over a field, finite-dimensional `V`,
  nondegenerate `B`) it makes `H¹` a symplectic vector space.

## References

* W. M. Goldman, *The symplectic nature of fundamental groups of surfaces*, Advances in
  Mathematics 54 (1984), 200–225, §§1.4–1.5 (the cup product pairing on `H¹(π; 𝔤_Ad ρ)` and its
  nondegeneracy by Poincaré duality).
* K. S. Brown, *Cohomology of Groups*, Graduate Texts in Mathematics 87, Springer, 1982,
  Chapter V, §3 (cup products in the bar resolution).
* R. H. Fox, *Free differential calculus. I. Derivation in the free group ring*, Annals of
  Mathematics 57 (1953), 547–560.
-/

public section

open CategoryTheory Module groupCohomology TauCeti TauCeti.SurfaceGroup
open FreeGroup (of)

namespace TauCeti.SurfaceGroup

variable {g : ℕ}

/-! ### Prefixes of the surface relator -/

/-- The product `[a₁, b₁] ⋯ [aₙ, bₙ]` of the first `n` handle commutators of the relator of the
closed surface group `S⁺(g, 0)`, in the free group. -/
def handlePrefix (g n : ℕ) : FreeGroup (OrientableGenerator g 0) :=
  ((List.ofFn (orientableHandle g 0)).take n).prod

theorem handlePrefix_def (g n : ℕ) :
    handlePrefix g n = ((List.ofFn (orientableHandle g 0)).take n).prod :=
  (rfl)

/-- The empty product of handles is trivial. -/
@[simp]
theorem handlePrefix_zero : handlePrefix g 0 = 1 := by
  simp [handlePrefix]

/-- The product of the handles grows by the `i`-th handle. -/
theorem handlePrefix_succ (i : Fin g) :
    handlePrefix g (i + 1) = handlePrefix g i * orientableHandle g 0 i := by
  rw [handlePrefix, handlePrefix, List.prod_take_succ _ _ (by simp), List.getElem_ofFn]

/-- The product of all the handles is the relator. -/
@[simp]
theorem handlePrefix_self : handlePrefix g g = orientableRelator g 0 := by
  rw [handlePrefix, List.take_of_length_le (by simp), orientableRelator_zero_eq_prod]

/-- A sum of increments across the handles telescopes to the increment across the relator. -/
theorem sum_handlePrefix_sub {M : Type*} [AddCommGroup M]
    (G : FreeGroup (OrientableGenerator g 0) → M) :
    ∑ i : Fin g, (G (handlePrefix g i * (of (.a i))⁻¹ * (of (.b i))⁻¹ * of (.a i) * of (.b i)) -
        G (handlePrefix g i)) =
      G (orientableRelator g 0) - G 1 := by
  have h (i : Fin g) : handlePrefix g i * (of (.a i))⁻¹ * (of (.b i))⁻¹ * of (.a i) * of (.b i) =
      handlePrefix g (i + 1) := by
    simp [handlePrefix_succ, orientableHandle_def, mul_assoc]
  simp_rw [h]
  rw [Fin.sum_univ_eq_sum_range (fun n ↦ G (handlePrefix g (n + 1)) - G (handlePrefix g n)) g,
    Finset.sum_range_sub (fun n ↦ G (handlePrefix g n)) g, handlePrefix_self, handlePrefix_zero]

end TauCeti.SurfaceGroup

namespace Representation

variable {g : ℕ}

section CommRing

variable {k : Type} [CommRing k] {V : Type} [AddCommGroup V] [Module k V]

/-! ### One handle of the cup product, over an arbitrary group -/

section Steps

variable {F : Type*} [Group F] {σ : Representation k F V} {B : LinearMap.BilinForm k V}
  {c c' : F → V}

/-- One letter of the cup product, symmetrized: for cocycles `c`, `c'` and an invariant form,
`B (c w) (σ w (c' x)) + B.flip (c' w) (σ w (c x))` is the increment of `w ↦ B (c w) (c' w)`
along `x`, corrected by `B (c x) (c' x)`. -/
private theorem cup_step_add_swap (hB : TauCeti.Representation.IsInvariantForm σ B)
    (hc : ∀ w w', c (w * w') = σ w (c w') + c w)
    (hc' : ∀ w w', c' (w * w') = σ w (c' w') + c' w) (w x : F) :
    B (c w) (σ w (c' x)) + B.flip (c' w) (σ w (c x)) =
      B (c (w * x)) (c' (w * x)) - B (c w) (c' w) - B (c x) (c' x) := by
  rw [hc, hc', LinearMap.BilinForm.flip_apply]
  simp only [map_add, LinearMap.add_apply, hB.apply]
  ring

/-- **One handle of the cup product, symmetrized.** The contributions of the four letters of a
handle `a⁻¹ b⁻¹ a b`, read after `q`, to `ω(c, c') + ω(c', c)` sum to the increment of
`w ↦ B (c w) (c' w)` across the handle: the corrections `B (c x) (c' x)` cancel because `a` and `b`
each occur once with each sign. -/
private theorem cup_handle_add_swap (hB : TauCeti.Representation.IsInvariantForm σ B)
    (hc : ∀ w w', c (w * w') = σ w (c w') + c w)
    (hc' : ∀ w w', c' (w * w') = σ w (c' w') + c' w) (q a b : F) :
    (B (c (q * a⁻¹ * b⁻¹)) (σ (q * a⁻¹ * b⁻¹) (c' a)) - B (c (q * a⁻¹)) (σ (q * a⁻¹) (c' a)) +
        (B (c (q * a⁻¹ * b⁻¹ * a)) (σ (q * a⁻¹ * b⁻¹ * a) (c' b)) -
          B (c (q * a⁻¹ * b⁻¹)) (σ (q * a⁻¹ * b⁻¹) (c' b)))) +
      (B.flip (c' (q * a⁻¹ * b⁻¹)) (σ (q * a⁻¹ * b⁻¹) (c a)) -
          B.flip (c' (q * a⁻¹)) (σ (q * a⁻¹) (c a)) +
        (B.flip (c' (q * a⁻¹ * b⁻¹ * a)) (σ (q * a⁻¹ * b⁻¹ * a) (c b)) -
          B.flip (c' (q * a⁻¹ * b⁻¹)) (σ (q * a⁻¹ * b⁻¹) (c b)))) =
      B (c (q * a⁻¹ * b⁻¹ * a * b)) (c' (q * a⁻¹ * b⁻¹ * a * b)) - B (c q) (c' q) := by
  have h₁ := cup_step_add_swap hB hc hc' (q * a⁻¹) a
  have h₂ := cup_step_add_swap hB hc hc' (q * a⁻¹ * b⁻¹) b
  have h₃ := cup_step_add_swap hB hc hc' (q * a⁻¹ * b⁻¹) a
  have h₄ := cup_step_add_swap hB hc hc' (q * a⁻¹ * b⁻¹ * a) b
  simp only [inv_mul_cancel_right] at h₁ h₂
  linear_combination h₃ - h₁ + h₄ - h₂

/-- One letter of the cup product of a coboundary `w ↦ σ w Y - Y` with a cocycle `c'`. -/
private theorem cup_step_coboundary (hB : TauCeti.Representation.IsInvariantForm σ B)
    (hc' : ∀ w w', c' (w * w') = σ w (c' w') + c' w) (Y : V) (w x : F) :
    B (σ w Y - Y) (σ w (c' x)) = B Y (c' x) - B Y (c' (w * x) - c' w) := by
  rw [hc', add_sub_cancel_right, map_sub, LinearMap.sub_apply, hB.apply]

/-- **One handle of the cup product of a coboundary.** The contributions of the four letters of a
handle `a⁻¹ b⁻¹ a b`, read after `q`, to `ω(δY, c')` sum to minus the increment of
`w ↦ B Y (c' w)` across the handle. -/
private theorem cup_handle_coboundary (hB : TauCeti.Representation.IsInvariantForm σ B)
    (hc' : ∀ w w', c' (w * w') = σ w (c' w') + c' w) (Y : V) (q a b : F) :
    B (σ (q * a⁻¹ * b⁻¹) Y - Y) (σ (q * a⁻¹ * b⁻¹) (c' a)) -
        B (σ (q * a⁻¹) Y - Y) (σ (q * a⁻¹) (c' a)) +
      (B (σ (q * a⁻¹ * b⁻¹ * a) Y - Y) (σ (q * a⁻¹ * b⁻¹ * a) (c' b)) -
        B (σ (q * a⁻¹ * b⁻¹) Y - Y) (σ (q * a⁻¹ * b⁻¹) (c' b))) =
      -(B Y (c' (q * a⁻¹ * b⁻¹ * a * b)) - B Y (c' q)) := by
  rw [cup_step_coboundary hB hc', cup_step_coboundary hB hc', cup_step_coboundary hB hc',
    cup_step_coboundary hB hc']
  simp only [inv_mul_cancel_right, map_sub]
  ring

/-- **One handle of a tuple pairing to zero with everything.** Let `c` be a cocycle vanishing at
`q`, and suppose the coefficients of the values at `a` and `b` in the cup product with `c`
vanish, that is `σ p₂⁻¹ (c p₂) = σ p₁⁻¹ (c p₁)` and `σ p₃⁻¹ (c p₃) = σ p₂⁻¹ (c p₂)` for
`p₁ = q a⁻¹`, `p₂ = q a⁻¹ b⁻¹`, `p₃ = q a⁻¹ b⁻¹ a`. Then `c` vanishes at `a`, at `b` and after
the handle. The inverse rule `hinv` is passed in, as the caller has it for Fox maps
(`Representation.foxMap_inv`). -/
private theorem cup_handle_eq_zero (hc : ∀ w w', c (w * w') = σ w (c w') + c w)
    (hinv : ∀ x, c x⁻¹ = -σ x⁻¹ (c x)) (q a b : F) (hq : c q = 0)
    (h₁ : σ (q * a⁻¹ * b⁻¹)⁻¹ (c (q * a⁻¹ * b⁻¹)) = σ (q * a⁻¹)⁻¹ (c (q * a⁻¹)))
    (h₂ : σ (q * a⁻¹ * b⁻¹ * a)⁻¹ (c (q * a⁻¹ * b⁻¹ * a)) =
      σ (q * a⁻¹ * b⁻¹)⁻¹ (c (q * a⁻¹ * b⁻¹))) :
    c a = 0 ∧ c b = 0 ∧ c (q * a⁻¹ * b⁻¹ * a * b) = 0 := by
  -- Write `e w = σ w⁻¹ (c w)`, which satisfies `e (w x) = σ x⁻¹ (e w) + e x`.
  have he (w x : F) : σ (w * x)⁻¹ (c (w * x)) = σ x⁻¹ (σ w⁻¹ (c w)) + σ x⁻¹ (c x) := by
    simp [hc, mul_apply_eq_comp, add_comm]
  -- The values of `e` along the handle.
  have e₁ : σ (q * a⁻¹)⁻¹ (c (q * a⁻¹)) = -c a := by
    rw [he, hq, hinv]
    simp
  have e₂ : σ (q * a⁻¹ * b⁻¹)⁻¹ (c (q * a⁻¹ * b⁻¹)) = -σ b (c a) - c b := by
    rw [he, e₁, hinv]
    simp [sub_eq_add_neg]
  have e₃ : σ (q * a⁻¹ * b⁻¹ * a)⁻¹ (c (q * a⁻¹ * b⁻¹ * a)) =
      σ a⁻¹ (-σ b (c a) - c b) + σ a⁻¹ (c a) := by
    rw [he, e₂]
  rw [e₂, e₁] at h₁
  rw [e₃, e₂, h₁] at h₂
  have ha : c a = 0 := by simpa using h₂
  have hb : c b = 0 := by simpa [ha] using h₁
  have hp₃ : c (q * a⁻¹ * b⁻¹ * a) = 0 := by
    simpa [ha, hb] using congrArg (σ (q * a⁻¹ * b⁻¹ * a)) e₃
  refine ⟨ha, hb, ?_⟩
  rw [hc, hp₃, hb]
  simp

end Steps

/-! ### The cup product pairing on tuples -/

variable (ρ : Representation k (Orientable g 0) V) (B : LinearMap.BilinForm k V)

/-- The term `(v, v') ↦ B (c_v w) (ρ w (v' x))` of the cup product: the cup product of the free
cocycles of `v` and `v'` evaluated on the bar chain `[w | x]`. -/
private noncomputable def cupTerm (w : FreeGroup (OrientableGenerator g 0))
    (x : OrientableGenerator g 0) : LinearMap.BilinForm k (OrientableGenerator g 0 → V) :=
  B.compl₁₂ (foxMap (ρ.comp (PresentedGroup.mk _)) w)
    ((ρ.comp (PresentedGroup.mk _) w).comp (LinearMap.proj x))

/-- **The cup product pairing of a closed surface group, on tuples.** For tuples `v`, `v'` of
values at the generators of `S⁺(g, 0)`, the cup product of their free cocycles `c_v`, `c_{v'}`,
paired through `B` and evaluated on the fundamental chain of the relator: the `i`-th handle
`a⁻¹ b⁻¹ a b`, read after the product `q` of the earlier handles, contributes

`B (c_v p₂) (ρ p₂ (v' a)) - B (c_v p₁) (ρ p₁ (v' a)) + B (c_v p₃) (ρ p₃ (v' b)) -
  B (c_v p₂) (ρ p₂ (v' b))`

with `p₁ = q a⁻¹`, `p₂ = q a⁻¹ b⁻¹` and `p₃ = q a⁻¹ b⁻¹ a`
(`Representation.orientableCupPairing_apply`). On the tuples of values of one-cocycles of the
surface group it is Goldman's cup product pairing (`Representation.orientableCocyclesPairing`). -/
noncomputable def orientableCupPairing : LinearMap.BilinForm k (OrientableGenerator g 0 → V) :=
  ∑ i : Fin g,
    (cupTerm ρ B (handlePrefix g i * (of (.a i))⁻¹ * (of (.b i))⁻¹) (.a i) -
        cupTerm ρ B (handlePrefix g i * (of (.a i))⁻¹) (.a i) +
      (cupTerm ρ B (handlePrefix g i * (of (.a i))⁻¹ * (of (.b i))⁻¹ * of (.a i)) (.b i) -
        cupTerm ρ B (handlePrefix g i * (of (.a i))⁻¹ * (of (.b i))⁻¹) (.b i)))

/-- The defining formula, with the prefixes written through `handlePrefix`. -/
private theorem orientableCupPairing_apply' (v v' : OrientableGenerator g 0 → V) :
    orientableCupPairing ρ B v v' =
      ∑ i : Fin g,
        (B (foxMap (ρ.comp (PresentedGroup.mk _))
              (handlePrefix g i * (of (.a i))⁻¹ * (of (.b i))⁻¹) v)
            (ρ.comp (PresentedGroup.mk _) (handlePrefix g i * (of (.a i))⁻¹ * (of (.b i))⁻¹)
              (v' (.a i))) -
          B (foxMap (ρ.comp (PresentedGroup.mk _)) (handlePrefix g i * (of (.a i))⁻¹) v)
            (ρ.comp (PresentedGroup.mk _) (handlePrefix g i * (of (.a i))⁻¹) (v' (.a i))) +
        (B (foxMap (ρ.comp (PresentedGroup.mk _))
              (handlePrefix g i * (of (.a i))⁻¹ * (of (.b i))⁻¹ * of (.a i)) v)
            (ρ.comp (PresentedGroup.mk _)
              (handlePrefix g i * (of (.a i))⁻¹ * (of (.b i))⁻¹ * of (.a i)) (v' (.b i))) -
          B (foxMap (ρ.comp (PresentedGroup.mk _))
              (handlePrefix g i * (of (.a i))⁻¹ * (of (.b i))⁻¹) v)
            (ρ.comp (PresentedGroup.mk _) (handlePrefix g i * (of (.a i))⁻¹ * (of (.b i))⁻¹)
              (v' (.b i))))) := by
  simp only [orientableCupPairing, cupTerm, LinearMap.sum_apply, LinearMap.add_apply,
    LinearMap.sub_apply, LinearMap.compl₁₂_apply, LinearMap.comp_apply, LinearMap.proj_apply]

/-- The defining formula of `Representation.orientableCupPairing`, with
`q = handlePrefix g i` the product of the handles before the `i`-th one and `c_v w = foxMap _ w v`
the free cocycle of `v`. -/
theorem orientableCupPairing_apply (v v' : OrientableGenerator g 0 → V) :
    orientableCupPairing ρ B v v' =
      ∑ i : Fin g,
        let σ := ρ.comp (PresentedGroup.mk _)
        let q := handlePrefix g i
        let a := of (OrientableGenerator.a (m := 0) i)
        let b := of (OrientableGenerator.b (m := 0) i)
        (B (foxMap σ (q * a⁻¹ * b⁻¹) v) (σ (q * a⁻¹ * b⁻¹) (v' (.a i))) -
            B (foxMap σ (q * a⁻¹) v) (σ (q * a⁻¹) (v' (.a i))) +
          (B (foxMap σ (q * a⁻¹ * b⁻¹ * a) v) (σ (q * a⁻¹ * b⁻¹ * a) (v' (.b i))) -
            B (foxMap σ (q * a⁻¹ * b⁻¹) v) (σ (q * a⁻¹ * b⁻¹) (v' (.b i))))) :=
  -- The statement is `orientableCupPairing_apply'` with the `let`s unfolded.
  orientableCupPairing_apply' ρ B v v'

variable {ρ B}

/-- **The cup product is graded commutative up to the relator.** For an invariant form,
`ω_B(v, v') + ω_{B.flip}(v', v) = B (c_v(r)) (c_{v'}(r))`, where `c_v(r)` is the Fox map of the
relator at `v`. In particular, for a symmetric form the pairing is skew-symmetric on the tuples of
values of one-cocycles of the surface group. -/
theorem orientableCupPairing_add_swap (hB : TauCeti.Representation.IsInvariantForm ρ B)
    (v v' : OrientableGenerator g 0 → V) :
    orientableCupPairing ρ B v v' + orientableCupPairing ρ B.flip v' v =
      B (foxMap (ρ.comp (PresentedGroup.mk _)) (orientableRelator g 0) v)
        (foxMap (ρ.comp (PresentedGroup.mk _)) (orientableRelator g 0) v') := by
  set σ := ρ.comp (PresentedGroup.mk {orientableRelator g 0})
  have h := sum_handlePrefix_sub (g := g) fun w ↦ B (foxMap σ w v) (foxMap σ w v')
  rw [foxMap_one, LinearMap.zero_apply, map_zero, LinearMap.zero_apply, sub_zero] at h
  rw [orientableCupPairing_apply', orientableCupPairing_apply', ← Finset.sum_add_distrib, ← h]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  have := cup_handle_add_swap (hB.comp _) (c := fun w ↦ foxMap σ w v)
    (c' := fun w ↦ foxMap σ w v') (fun w w' ↦ foxMap_mul σ w w' v)
    (fun w w' ↦ foxMap_mul σ w w' v') (handlePrefix g i) (of (.a i)) (of (.b i))
  simpa only [foxMap_of] using this

/-- **The cup product with a coboundary.** For an invariant form, the tuple
`δY = (ρ x Y - Y)ₓ` of values of the coboundary of `Y` pairs with `v` to `-B Y (c_v(r))`, where
`c_v(r)` is the Fox map of the relator at `v`. -/
theorem orientableCupPairing_coboundary (hB : TauCeti.Representation.IsInvariantForm ρ B)
    (Y : V) (v : OrientableGenerator g 0 → V) :
    orientableCupPairing ρ B (fun x ↦ ρ (PresentedGroup.of x) Y - Y) v =
      -B Y (foxMap (ρ.comp (PresentedGroup.mk _)) (orientableRelator g 0) v) := by
  set σ := ρ.comp (PresentedGroup.mk {orientableRelator g 0})
  have h := sum_handlePrefix_sub (g := g) fun w ↦ B Y (foxMap σ w v)
  rw [foxMap_one, LinearMap.zero_apply, map_zero, sub_zero] at h
  rw [orientableCupPairing_apply', ← h, ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  have := cup_handle_coboundary (hB.comp _) (c' := fun w ↦ foxMap σ w v)
    (fun w w' ↦ foxMap_mul σ w w' v) Y (handlePrefix g i) (of (.a i)) (of (.b i))
  simpa only [foxMap_of, foxMap_coboundary] using this

/-- The pairing of `v` with a tuple supported at the generator `a_i`. -/
private theorem orientableCupPairing_single_a (v : OrientableGenerator g 0 → V) (i : Fin g)
    (y : V) :
    orientableCupPairing ρ B v (Pi.single (.a i) y) =
      B (foxMap (ρ.comp (PresentedGroup.mk _))
          (handlePrefix g i * (of (.a i))⁻¹ * (of (.b i))⁻¹) v)
        (ρ.comp (PresentedGroup.mk _) (handlePrefix g i * (of (.a i))⁻¹ * (of (.b i))⁻¹) y) -
      B (foxMap (ρ.comp (PresentedGroup.mk _)) (handlePrefix g i * (of (.a i))⁻¹) v)
        (ρ.comp (PresentedGroup.mk _) (handlePrefix g i * (of (.a i))⁻¹) y) := by
  rw [orientableCupPairing_apply', Finset.sum_eq_single i (fun j _ hj ↦ by simp [hj])
    (by simp)]
  simp

/-- The pairing of `v` with a tuple supported at the generator `b_i`. -/
private theorem orientableCupPairing_single_b (v : OrientableGenerator g 0 → V) (i : Fin g)
    (y : V) :
    orientableCupPairing ρ B v (Pi.single (.b i) y) =
      B (foxMap (ρ.comp (PresentedGroup.mk _))
          (handlePrefix g i * (of (.a i))⁻¹ * (of (.b i))⁻¹ * of (.a i)) v)
        (ρ.comp (PresentedGroup.mk _)
          (handlePrefix g i * (of (.a i))⁻¹ * (of (.b i))⁻¹ * of (.a i)) y) -
      B (foxMap (ρ.comp (PresentedGroup.mk _))
          (handlePrefix g i * (of (.a i))⁻¹ * (of (.b i))⁻¹) v)
        (ρ.comp (PresentedGroup.mk _) (handlePrefix g i * (of (.a i))⁻¹ * (of (.b i))⁻¹) y) := by
  rw [orientableCupPairing_apply', Finset.sum_eq_single i (fun j _ hj ↦ by simp [hj])
    (by simp)]
  simp

/-! ### Adding a handle along a trivial generator -/

/-- The product of the first `n ≤ g` handles of `S⁺(g + 1, 0)` is the image of the product of the
first `n` handles of `S⁺(g, 0)`. -/
private theorem map_castSucc_handlePrefix {n : ℕ} (hn : n ≤ g) :
    FreeGroup.map OrientableGenerator.castSucc (handlePrefix g n) = handlePrefix (g + 1) n := by
  induction n with
  | zero => simp [handlePrefix_zero]
  | succ n ih =>
    -- Both prefixes grow by the `n`-th handle, and the generator inclusion maps one to the other.
    have h := handlePrefix_succ (g := g) ⟨n, hn⟩
    have h' := handlePrefix_succ (g := g + 1) ⟨n, by omega⟩
    simp only at h h'
    simp [h, h', ih (by omega)]

/-- **The cup product pairing is unchanged by a handle along a trivial generator.** Let `ρ'` be a
representation of `S⁺(g + 1, 0)` which agrees with the representation `ρ` of `S⁺(g, 0)` on the
generators `aᵢ`, `bᵢ` of the first `g` handles, and in which the last generator `b_(g+1)` acts
trivially. For tuples `v`, `v'` of values at the generators of `S⁺(g + 1, 0)` which vanish at
`b_(g+1)`, the cup product pairing of `v` and `v'` for `ρ'` is the cup product pairing for `ρ` of
their restrictions to the generators of `S⁺(g, 0)`, whatever their values at `a_(g+1)`: the last
handle contributes nothing. -/
theorem orientableCupPairing_comp_castSucc {ρ' : Representation k (Orientable (g + 1) 0) V}
    (ha : ∀ i : Fin g, ρ' (Orientable.a (g + 1) 0 i.castSucc) = ρ (Orientable.a g 0 i))
    (hb : ∀ i : Fin g, ρ' (Orientable.b (g + 1) 0 i.castSucc) = ρ (Orientable.b g 0 i))
    (hlast : ρ' (Orientable.b (g + 1) 0 (Fin.last g)) = 1)
    {v v' : OrientableGenerator (g + 1) 0 → V} (hv : v (.b (Fin.last g)) = 0)
    (hv' : v' (.b (Fin.last g)) = 0) :
    orientableCupPairing ρ B (v ∘ OrientableGenerator.castSucc)
        (v' ∘ OrientableGenerator.castSucc) = orientableCupPairing ρ' B v v' := by
  rw [← add_zero (orientableCupPairing ρ B _ _), orientableCupPairing_apply',
    orientableCupPairing_apply', Fin.sum_univ_castSucc]
  set σ := ρ.comp (PresentedGroup.mk {orientableRelator g 0})
  set σ' := ρ'.comp (PresentedGroup.mk {orientableRelator (g + 1) 0})
  set φ := FreeGroup.map (OrientableGenerator.castSucc (g := g) (m := 0))
  -- Pulled back to the free group of `S⁺(g, 0)`, the representation `ρ'` is `ρ`.
  have hσ : σ'.comp φ = σ := FreeGroup.ext_hom _ _ fun
    | .a i => by simpa [σ, σ', φ, Orientable.a_def, PresentedGroup.of] using ha i
    | .b i => by simpa [σ, σ', φ, Orientable.b_def, PresentedGroup.of] using hb i
    | .peripheral j => j.elim0
  have hσw (w : FreeGroup (OrientableGenerator g 0)) : σ' (φ w) = σ w := by
    rw [← MonoidHom.comp_apply, hσ]
  have hfox (w : FreeGroup (OrientableGenerator g 0)) :
      foxMap σ' (φ w) v = foxMap σ w (v ∘ OrientableGenerator.castSucc) := by
    rw [foxMap_map, hσ]
  congr 1
  · -- The first `g` handles of `S⁺(g + 1, 0)` are the images of those of `S⁺(g, 0)`.
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    have hq : handlePrefix (g + 1) (i.castSucc : ℕ) = φ (handlePrefix g i) := by
      rw [Fin.val_castSucc, map_castSucc_handlePrefix i.isLt.le]
    have ha' : (of (.a i.castSucc) : FreeGroup (OrientableGenerator (g + 1) 0)) =
        φ (of (.a i)) := by simp [φ]
    have hb' : (of (.b i.castSucc) : FreeGroup (OrientableGenerator (g + 1) 0)) =
        φ (of (.b i)) := by simp [φ]
    simp only [hq, ha', hb', ← map_inv, ← map_mul, hσw, hfox, Function.comp_apply,
      OrientableGenerator.castSucc_a, OrientableGenerator.castSucc_b]
  · -- In the last handle `b_(g+1)` acts trivially and both tuples vanish there, so its four
    -- contributions cancel in pairs.
    have hb₁ : σ' (of (.b (Fin.last g))) = 1 := by
      simpa [σ', Orientable.b_def, PresentedGroup.of] using hlast
    have hb₁' : σ' (of (.b (Fin.last g)))⁻¹ = 1 := by
      have h := map_mul σ' (of (.b (Fin.last g))) (of (.b (Fin.last g)))⁻¹
      rwa [mul_inv_cancel, map_one, hb₁, one_mul, eq_comm] at h
    simp [hv', foxMap_mul, foxMap_inv, hv, hb₁']

/-! ### The cup product pairing on one-cocycles -/

variable (ρ B) in
/-- **Goldman's cup product pairing on the one-cocycles of a closed surface group.** The cup
product pairing `Representation.orientableCupPairing` evaluated on the values at the generators
of two one-cocycles of `S⁺(g, 0)`: `u ↦ u'` paired through `B` and evaluated, by the cup product,
on the fundamental class of the surface. -/
noncomputable def orientableCocyclesPairing : LinearMap.BilinForm k (cocycles₁ (Rep.of ρ)) :=
  (orientableCupPairing ρ B).compl₁₂ (cocyclesEvalOf ρ) (cocyclesEvalOf ρ)

theorem orientableCocyclesPairing_apply (f f' : cocycles₁ (Rep.of ρ)) :
    orientableCocyclesPairing ρ B f f' =
      orientableCupPairing ρ B (cocyclesEvalOf ρ f) (cocyclesEvalOf ρ f') :=
  (rfl)

/-- **The cup product pairing on one-cocycles is skew-symmetric**, up to exchanging the
arguments of the invariant form: `ω_B(f', f) = -ω_{B.flip}(f, f')`. For a symmetric form this is
skew-symmetry. -/
theorem orientableCocyclesPairing_swap (hB : TauCeti.Representation.IsInvariantForm ρ B)
    (f f' : cocycles₁ (Rep.of ρ)) :
    orientableCocyclesPairing ρ B f' f = -orientableCocyclesPairing ρ B.flip f f' := by
  have h := orientableCupPairing_add_swap hB (cocyclesEvalOf ρ f') (cocyclesEvalOf ρ f)
  rw [foxMap_cocyclesEvalOf_eq_zero_of_mem ρ f' (Set.mem_singleton _), map_zero,
    LinearMap.zero_apply] at h
  rw [orientableCocyclesPairing_apply, orientableCocyclesPairing_apply]
  linear_combination h

/-- **A coboundary pairs to zero with every one-cocycle**, for an invariant form. -/
theorem orientableCocyclesPairing_eq_zero_of_mem_coboundaries₁
    (hB : TauCeti.Representation.IsInvariantForm ρ B) {f : cocycles₁ (Rep.of ρ)}
    (hf : ⇑f ∈ coboundaries₁ (Rep.of ρ)) (f' : cocycles₁ (Rep.of ρ)) :
    orientableCocyclesPairing ρ B f f' = 0 := by
  obtain ⟨Y, hY⟩ := hf
  have hv : cocyclesEvalOf ρ f = fun x ↦ ρ (PresentedGroup.of x) Y - Y := funext fun x ↦ by
    rw [cocyclesEvalOf_apply, ← hY, d₀₁_hom_apply, Rep.of_ρ]
  rw [orientableCocyclesPairing_apply, hv, orientableCupPairing_coboundary hB,
    foxMap_cocyclesEvalOf_eq_zero_of_mem ρ f' (Set.mem_singleton _), map_zero, neg_zero]

/-! ### The cup product pairing on the first cohomology -/

private theorem ker_H1π_le_ker (hB : TauCeti.Representation.IsInvariantForm ρ B) :
    LinearMap.ker (H1π (Rep.of ρ)).hom ≤ LinearMap.ker (orientableCocyclesPairing ρ B) :=
  fun f hf ↦ LinearMap.ext fun f' ↦
    orientableCocyclesPairing_eq_zero_of_mem_coboundaries₁ hB ((H1π_eq_zero_iff f).1 hf) f'

private theorem ker_H1π_le_ker_flip (hB : TauCeti.Representation.IsInvariantForm ρ B) :
    LinearMap.ker (H1π (Rep.of ρ)).hom ≤ LinearMap.ker (orientableCocyclesPairing ρ B).flip :=
  fun f hf ↦ LinearMap.ext fun f' ↦ by
    rw [LinearMap.BilinForm.flip_apply, orientableCocyclesPairing_swap hB,
      orientableCocyclesPairing_eq_zero_of_mem_coboundaries₁ hB.flip ((H1π_eq_zero_iff f).1 hf),
      neg_zero, LinearMap.zero_apply]

variable (ρ B) in
/-- **The cup product pairing on the first cohomology of a closed surface group.** For an
invariant form `B`, Goldman's cup product pairing on `Z¹(S⁺(g, 0), V)` kills the coboundaries on
both sides, so it descends to a bilinear form on `H¹(S⁺(g, 0), V)`. When `B` is nondegenerate
and `V` finite-dimensional it is nondegenerate
(`Representation.nondegenerate_orientableH1Pairing`), and when `B` is symmetric and doubling is
injective on `k` it is alternating (`Representation.isAlt_orientableH1Pairing`). -/
noncomputable def orientableH1Pairing (hB : TauCeti.Representation.IsInvariantForm ρ B) :
    LinearMap.BilinForm k (H1 (Rep.of ρ)) :=
  LinearMap.BilinForm.congr (LinearMap.quotKerEquivOfSurjective _ (H1π_surjective (Rep.of ρ)))
    (LinearMap.liftQ₂ _ _ (orientableCocyclesPairing ρ B) (ker_H1π_le_ker hB)
      (ker_H1π_le_ker_flip hB))

/-- The pairing of the classes of two one-cocycles is their cup product pairing. -/
@[simp]
theorem orientableH1Pairing_H1π (hB : TauCeti.Representation.IsInvariantForm ρ B)
    (f f' : cocycles₁ (Rep.of ρ)) :
    orientableH1Pairing ρ B hB (H1π (Rep.of ρ) f) (H1π (Rep.of ρ) f') =
      orientableCocyclesPairing ρ B f f' := by
  have h (f : cocycles₁ (Rep.of ρ)) :
      (LinearMap.quotKerEquivOfSurjective _ (H1π_surjective (Rep.of ρ))).symm (H1π (Rep.of ρ) f) =
        Submodule.Quotient.mk f :=
    (LinearEquiv.symm_apply_eq _).2 (LinearMap.quotKerEquivOfSurjective_apply_mk _ _ f).symm
  rw [orientableH1Pairing, LinearMap.BilinForm.congr_apply, h, h]
  exact LinearMap.liftQ₂_mk _ _ f f'

/-- **The cup product pairing on `H¹` is skew-symmetric**, up to exchanging the arguments of the
invariant form: `ω_B(y, x) = -ω_{B.flip}(x, y)`. -/
theorem orientableH1Pairing_swap (hB : TauCeti.Representation.IsInvariantForm ρ B)
    (x y : H1 (Rep.of ρ)) :
    orientableH1Pairing ρ B hB y x = -orientableH1Pairing ρ B.flip hB.flip x y := by
  induction x using H1_induction_on with | h f =>
  induction y using H1_induction_on with | h f' =>
  rw [orientableH1Pairing_H1π, orientableH1Pairing_H1π, orientableCocyclesPairing_swap hB]

/-- **The cup product pairing on `H¹` is alternating** for a symmetric invariant form, when
doubling is injective on `k`. Together with `Representation.nondegenerate_orientableH1Pairing`
(over a field, finite-dimensional `V`, nondegenerate `B`) it makes `H¹(S⁺(g, 0), V)` a symplectic
vector space. -/
theorem isAlt_orientableH1Pairing (h2 : IsSMulRegular k (2 : ℕ))
    (hB : TauCeti.Representation.IsInvariantForm ρ B) (hBs : B.IsSymm) :
    (orientableH1Pairing ρ B hB).IsAlt := by
  have hflip : orientableH1Pairing ρ B.flip hB.flip = orientableH1Pairing ρ B hB := by
    congr 1
    exact LinearMap.BilinForm.isSymm_iff_flip.1 hBs
  refine .of_neg_eq_flip h2 fun x y ↦ ?_
  rw [orientableH1Pairing_swap hB, hflip, neg_neg]

end CommRing

/-! ### Poincaré duality over a field -/

section Field

variable {k : Type} [Field k] {V : Type} [AddCommGroup V] [Module k V]
  {ρ : Representation k (Orientable g 0) V} {B : LinearMap.BilinForm k V}

/-- **The cup product pairing on tuples is nondegenerate.** For a nondegenerate invariant form on
a finite-dimensional `V`, the cup product pairing on `V^{2g}` is nondegenerate: reading off the
coefficients of the values at `a_i` and `b_i` handle by handle, a tuple pairing to zero with
every tuple vanishes. -/
theorem nondegenerate_orientableCupPairing [FiniteDimensional k V]
    (hB : TauCeti.Representation.IsInvariantForm ρ B) (hB' : B.Nondegenerate) :
    (orientableCupPairing ρ B).Nondegenerate := by
  refine LinearMap.BilinForm.Nondegenerate.ofSeparatingLeft fun v hv ↦ ?_
  set σ := ρ.comp (PresentedGroup.mk {orientableRelator g 0})
  have hσ := hB.comp (PresentedGroup.mk {orientableRelator g 0})
  -- A coefficient of the pairing vanishing for every value forces two translated values of the
  -- free cocycle to agree.
  have hcoef {p₁ p₂ : FreeGroup (OrientableGenerator g 0)}
      (h : ∀ y, B (foxMap σ p₂ v) (σ p₂ y) - B (foxMap σ p₁ v) (σ p₁ y) = 0) :
      σ p₂⁻¹ (foxMap σ p₂ v) = σ p₁⁻¹ (foxMap σ p₁ v) := by
    refine sub_eq_zero.mp (hB'.1 _ fun y ↦ ?_)
    rw [map_sub, LinearMap.sub_apply, hσ.apply_left, hσ.apply_left, inv_inv, inv_inv, h]
  have key (n : ℕ) (hn : n ≤ g) : foxMap σ (handlePrefix g n) v = 0 ∧
      ∀ j : Fin g, (j : ℕ) < n → v (.a j) = 0 ∧ v (.b j) = 0 := by
    induction n with
    | zero =>
      exact ⟨by rw [handlePrefix_zero, foxMap_one, LinearMap.zero_apply],
        fun j hj ↦ absurd hj (Nat.not_lt_zero _)⟩
    | succ n ih =>
      obtain ⟨hq, hprev⟩ := ih (by omega)
      set i : Fin g := ⟨n, by omega⟩
      have hi : (i : ℕ) = n := Fin.val_mk _
      have h₁ := hcoef fun y ↦ (orientableCupPairing_single_a v i y).symm.trans (hv _)
      have h₂ := hcoef fun y ↦ (orientableCupPairing_single_b v i y).symm.trans (hv _)
      obtain ⟨ha, hb, hnext⟩ := cup_handle_eq_zero (c := fun w ↦ foxMap σ w v)
        (fun w w' ↦ foxMap_mul σ w w' v) (fun w ↦ foxMap_inv σ w v) (handlePrefix g i)
        (of (.a i)) (of (.b i)) hq h₁ h₂
      refine ⟨?_, fun j hj ↦ ?_⟩
      · rw [← hi, handlePrefix_succ, orientableHandle_def]
        simpa only [mul_assoc] using hnext
      · rcases Nat.lt_succ_iff_lt_or_eq.1 hj with hj | hj
        · exact hprev j hj
        · obtain rfl : j = i := Fin.ext hj
          exact ⟨by simpa only [foxMap_of] using ha, by simpa only [foxMap_of] using hb⟩
  funext x
  rcases x with j | j | j
  · exact ((key g le_rfl).2 j j.isLt).1
  · exact ((key g le_rfl).2 j j.isLt).2
  · exact j.elim0

/-- **The annihilator of the cocycles is the space of coboundaries.** For a nondegenerate
invariant form on a finite-dimensional `V`, the tuples pairing to zero with the values of every
one-cocycle are the values of the coboundaries. The coboundaries lie in the annihilator, and both
have dimension `dim V - dim V^π`: the annihilator by nondegeneracy and the dimension
`(2g - 1) dim V + dim V^π` of the cocycles. -/
private theorem flip_orthogonal_range_cocyclesEvalOf [FiniteDimensional k V]
    (hB : TauCeti.Representation.IsInvariantForm ρ B) (hB' : B.Nondegenerate) :
    (orientableCupPairing ρ B).flip.orthogonal (LinearMap.range (cocyclesEvalOf ρ)) =
      LinearMap.range (cocyclesEvalOf ρ ∘ₗ d₀₁ToCocycles₁ (Rep.of ρ)) := by
  set Z := LinearMap.range (cocyclesEvalOf ρ)
  have hle : LinearMap.range (cocyclesEvalOf ρ ∘ₗ d₀₁ToCocycles₁ (Rep.of ρ)) ≤
      (orientableCupPairing ρ B).flip.orthogonal Z := by
    rintro _ ⟨Y, rfl⟩
    rw [LinearMap.BilinForm.mem_orthogonal_iff]
    rintro _ ⟨f', rfl⟩
    rw [LinearMap.BilinForm.flip_apply, LinearMap.comp_apply, ← orientableCocyclesPairing_apply]
    exact orientableCocyclesPairing_eq_zero_of_mem_coboundaries₁ hB
      ⟨Y, (coe_d₀₁ToCocycles₁ Y).symm⟩ f'
  refine (Submodule.eq_of_le_of_finrank_le hle ?_).symm
  -- The dimension count.
  have hω := LinearMap.BilinForm.finrank_orthogonal
    (nondegenerate_orientableCupPairing hB hB').flip Z
  have hZ : finrank k Z = finrank k (cocycles₁ (Rep.of ρ)) :=
    LinearMap.finrank_range_of_inj (cocyclesEvalOf_injective ρ)
  have hcoc := finrank_cocycles₁_orientable_add_finrank_of_isInvariantForm ρ hB hB'
  have hall : finrank k (OrientableGenerator g 0 → V) = 2 * g * finrank k V := by
    simp [Module.finrank_pi_fintype, card_orientableGenerator]
  -- The kernel of `Y ↦ (ρ x Y - Y)ₓ` consists of invariants.
  have hker : LinearMap.ker (cocyclesEvalOf ρ ∘ₗ d₀₁ToCocycles₁ (Rep.of ρ)) ≤ ρ.invariants := by
    intro Y hY
    rw [LinearMap.mem_ker, LinearMap.comp_apply, ← map_zero (cocyclesEvalOf ρ)] at hY
    rw [← Rep.of_ρ _ ρ, ← d₀₁_ker_eq_invariants, LinearMap.mem_ker, ← coe_d₀₁ToCocycles₁,
      cocyclesEvalOf_injective ρ hY]
    simp
  have hrn : finrank k (LinearMap.range (cocyclesEvalOf ρ ∘ₗ d₀₁ToCocycles₁ (Rep.of ρ))) +
      finrank k (LinearMap.ker (cocyclesEvalOf ρ ∘ₗ d₀₁ToCocycles₁ (Rep.of ρ))) = finrank k V :=
    LinearMap.finrank_range_add_finrank_ker _
  have hinv : finrank k (LinearMap.ker (cocyclesEvalOf ρ ∘ₗ d₀₁ToCocycles₁ (Rep.of ρ))) ≤
      finrank k ρ.invariants :=
    Submodule.finrank_mono hker
  rw [hall, hZ] at hω
  omega

/-- **Poincaré duality on the one-cocycles of a closed surface group.** For a nondegenerate
invariant form on a finite-dimensional `V`, a one-cocycle pairs to zero with every one-cocycle
exactly when it is a coboundary: the radical of the cup product pairing on `Z¹(π, V)` is
`B¹(π, V)`. -/
theorem forall_orientableCocyclesPairing_eq_zero_iff [FiniteDimensional k V]
    (hB : TauCeti.Representation.IsInvariantForm ρ B) (hB' : B.Nondegenerate)
    (f : cocycles₁ (Rep.of ρ)) :
    (∀ f', orientableCocyclesPairing ρ B f f' = 0) ↔ ⇑f ∈ coboundaries₁ (Rep.of ρ) := by
  refine ⟨fun hf ↦ ?_, fun hf f' ↦ orientableCocyclesPairing_eq_zero_of_mem_coboundaries₁ hB hf f'⟩
  have hmem : cocyclesEvalOf ρ f ∈
      (orientableCupPairing ρ B).flip.orthogonal (LinearMap.range (cocyclesEvalOf ρ)) := by
    rw [LinearMap.BilinForm.mem_orthogonal_iff]
    rintro _ ⟨f', rfl⟩
    exact hf f'
  rw [flip_orthogonal_range_cocyclesEvalOf hB hB'] at hmem
  obtain ⟨Y, hY⟩ := hmem
  rw [LinearMap.comp_apply] at hY
  exact ⟨Y, (coe_d₀₁ToCocycles₁ Y).symm.trans
    (congrArg Subtype.val (cocyclesEvalOf_injective ρ hY))⟩

/-- A class pairing to zero, on the left, with every class is zero. -/
private theorem separatingLeft_orientableH1Pairing [FiniteDimensional k V]
    (hB : TauCeti.Representation.IsInvariantForm ρ B) (hB' : B.Nondegenerate) :
    LinearMap.SeparatingLeft (orientableH1Pairing ρ B hB) := fun x hx ↦ by
  induction x using H1_induction_on with | h f =>
  refine (H1π_eq_zero_iff f).2 ((forall_orientableCocyclesPairing_eq_zero_iff hB hB' f).1
    fun f' ↦ ?_)
  rw [← orientableH1Pairing_H1π hB]
  exact hx _

/-- **Poincaré duality in degree one for closed surface groups.** For a nondegenerate invariant
form on a finite-dimensional `V`, the cup product pairing on `H¹(S⁺(g, 0), V)` is
nondegenerate. -/
theorem nondegenerate_orientableH1Pairing [FiniteDimensional k V]
    (hB : TauCeti.Representation.IsInvariantForm ρ B) (hB' : B.Nondegenerate) :
    (orientableH1Pairing ρ B hB).Nondegenerate :=
  ⟨separatingLeft_orientableH1Pairing hB hB', fun y hy ↦
    separatingLeft_orientableH1Pairing hB.flip hB'.flip y fun x ↦ by
      rw [← neg_eq_zero, ← orientableH1Pairing_swap hB, hy]⟩

end Field

end Representation
