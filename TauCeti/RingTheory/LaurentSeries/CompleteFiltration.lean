/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LinearAlgebra.Submodule.CompleteFiltration
public import TauCeti.RingTheory.LaurentSeries.Lattice

/-!
# Solving equations in Laurent series term by term

The lattices `U_a(V) ⊇ U_(a+1)(V) ⊇ ⋯` of Laurent series whose coefficients vanish below `a`,
`a + 1`, … form a complete separated filtration: a sequence of series whose consecutive
differences have higher and higher order converges coefficientwise. So a linear operator `T`
that shifts the order by a fixed amount and hits every leading coefficient is surjective between
the corresponding lattices: `T f = g` is solved one coefficient at a time. Over a field of
characteristic zero, nonzero linear differential operators with Laurent series coefficients, acting
on series of large order, are of this kind; in characteristic `p` the derivative is not, since its
image has no `Xᵖ⁻¹` terms.

## Main statements

* `TauCeti.LaurentSeries.isCompleteFiltration_lattice`: the filtration `n ↦ U_(a+n)(V)` is complete
  and separated.
* `TauCeti.LaurentSeries.surjOn_lattice`: an operator which maps `U_(a+n)` to `U_(b+n)` and
  reaches every coefficient at `b + n` from a monomial at `a + n` maps `U_a` onto `U_b`.
-/

public section

open HahnSeries

namespace TauCeti.LaurentSeries

variable {R V W : Type*} [Ring R] [AddCommGroup V] [Module R V] [AddCommGroup W] [Module R W]

variable (R V) in
/-- The lattices `U_a(V) ⊇ U_(a+1)(V) ⊇ ⋯` form a complete separated filtration of the Laurent
series with coefficients in `V`. -/
theorem isCompleteFiltration_lattice (a : ℤ) :
    IsCompleteFiltration fun n : ℕ ↦ lattice R V (a + n) := by
  -- Pull back the filtration of `ℤ → V` in which the coordinate `m` has weight `m - a + 1`.
  let G (n : ℕ) : Submodule R (ℤ → V) :=
    ⨅ (m : ℤ) (_ : (m - a + 1).toNat < n), LinearMap.ker (LinearMap.proj m)
  have hG : IsCompleteFiltration G :=
    isCompleteFiltration_pi (fun m ↦ (m - a + 1).toNat) G fun n x ↦ by simp [G]
  let c : HahnSeries ℤ V →ₗ[R] ℤ → V := LinearMap.pi fun m ↦ coeff.linearMap m
  have hcoe (f : HahnSeries ℤ V) : c f = f.coeff :=
    funext fun m ↦ (LinearMap.pi_apply _ f m).trans (coeff.addMonoidHom_apply m f)
  have hc : Function.Injective c := fun f g h ↦ HahnSeries.ext (by rwa [hcoe, hcoe] at h)
  convert (hG.comp_add_right 1).comap c hc fun x hx ↦ ?_ with n
  · ext f
    simp only [mem_lattice_iff, Submodule.mem_comap, G, Submodule.mem_iInf, LinearMap.mem_ker,
      LinearMap.proj_apply, hcoe]
    exact forall_congr' fun m ↦ imp_congr_left (by lia)
  · have hx' : BddBelow (Function.support x) := by
      refine ⟨a, mem_lowerBounds.2 fun m hm ↦ ?_⟩
      contrapose! hm
      simp only [G, Submodule.mem_iInf, LinearMap.mem_ker, LinearMap.proj_apply] at hx
      exact Function.notMem_support.2 (hx m (by lia))
    exact ⟨ofSuppBddBelow x hx', by rw [hcoe, coeff_ofSuppBddBelow]⟩

variable (R V) in
/-- The order filtration inside the formal lattice is complete. -/
theorem isCompleteFiltration_lattice_comap (b : ℤ) :
    IsCompleteFiltration (fun n : ℕ ↦
      (lattice R V (b + n)).comap (lattice R V b).subtype) :=
  (isCompleteFiltration_lattice R V b).comap _ Subtype.val_injective (by simp)

/-- **Solving an equation term by term.** Let `T` be a linear operator on Laurent series which maps
`U_(a+n)(V)` to `U_(b+n)(W)` for every `n`, such that every `w` is the coefficient at `b + n` of
the image of some monomial at `a + n`. Then `T` maps `U_a(V)` onto `U_b(W)`. -/
theorem surjOn_lattice {a b : ℤ} (T : HahnSeries ℤ V →ₗ[R] HahnSeries ℤ W)
    (hT : ∀ n : ℕ, ∀ f ∈ lattice R V (a + n), T f ∈ lattice R W (b + n))
    (hcoeff : ∀ (n : ℕ) (w : W), ∃ v : V, (T (single (a + n) v)).coeff (b + n) = w) :
    Set.SurjOn T (lattice R V a) (lattice R W b) := by
  have h := (isCompleteFiltration_lattice R V a).surjOn
    (isCompleteFiltration_lattice R W b).eq_zero_of_forall_mem T
    (fun n ↦ Submodule.map_le_iff_le_comap.2 (hT n)) fun n z hz ↦ by
      obtain ⟨v, hv⟩ := hcoeff n (z.coeff (b + n))
      have hv' := single_mem_lattice (R := R) (le_refl (a + (n : ℤ))) v
      refine ⟨single (a + n) v, hv', ?_⟩
      rw [Nat.cast_add_one, ← add_assoc,
        mem_lattice_add_one_iff (Submodule.sub_mem _ hz (hT n _ hv')), coeff_sub, hv, sub_self]
  simpa using h

end TauCeti.LaurentSeries
