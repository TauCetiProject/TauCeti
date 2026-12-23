/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.Charpoly.Basic
public import TauCeti.RepresentationTheory.HeckeOperator.Basic
public import TauCeti.RepresentationTheory.LinearCharacter.Basic
import Mathlib.LinearAlgebra.Charpoly.ToMatrix
import TauCeti.GroupTheory.DoubleCoset.Basic
import TauCeti.GroupTheory.GroupAction.ConjAct
import TauCeti.LinearAlgebra.Matrix.Charpoly.Block
import TauCeti.Order.Extension.Linear
import TauCeti.RepresentationTheory.HeckeOperator.EquivariantMap
import TauCeti.RepresentationTheory.Intertwining.Subgroup

/-!
# The characteristic polynomial of a double coset operator on an induced representation

Let `ρ` be a representation of a group `G`, let `H` and `K` be subgroups of `G`, and let `l` be an
`H`-map from `ρ` to a character `χ` of `H`. For example, `ρ` is the representation induced from `χ`
and `l` is evaluation at `1`; for an unramified principal series of a `p`-adic group, `H` is a Borel
subgroup. Suppose that the double cosets in `H \ G / K` are represented by a finite family `x_j`,
and that a `K`-invariant vector `v` is determined by the values `l (ρ(x_j) v)`, which can be
prescribed.

Let `t ∈ G` with `[K : K ∩ t K t⁻¹]` finite, and suppose that `x_j t K = s_j x_j K` with `s_j ∈ H`.
If the double cosets are partially ordered in such a way that `x_j K t` only meets `H x_m K` for
`m ≤ j`, then the matrix of `[K t K]` on the `K`-invariants, in the coordinates `l (ρ(x_j) v)`, is
triangular for every linear extension of this order. If `x_j k t ∈ H x_j K` for `k ∈ K` only when
`k ∈ (K ∩ x_j⁻¹ H x_j) · t K t⁻¹`, then its diagonal entries are
```
[H ∩ x_j K x_j⁻¹ : H ∩ x_j K x_j⁻¹ ∩ (x_j t) K (x_j t)⁻¹] χ(s_j).
```
So the characteristic polynomial of `[K t K]` on the `K`-invariants is the product of the
`X - a_j`, where the `a_j` are these numbers. Nothing is assumed about their being different.

## Main results

* `Representation.IntertwiningMap.charpoly_doubleCosetOperator`: the characteristic polynomial of
  `[K t K]` on the `K`-invariants.

## References

* V. Pilloni, *Higher coherent cohomology and `p`-adic modular forms of singular weights*, Duke
  Math. J. 169 (2020), no. 9, 1647–1807, §5.1, for the parahoric subgroups of `GSp₄(ℚ_p)`.
-/

public section

open scoped Pointwise Polynomial

namespace Representation

open Polynomial in
/-- **The characteristic polynomial of a double coset operator on an induced representation.** Let
`l` be an `H`-map from `ρ` to a character `χ` of `H`, and let `x j` represent the double cosets in
`H \ G / K`, such that `v ↦ (l (ρ(x_j) v))_j` identifies the `K`-invariants of `ρ` with the
functions of `j`. Let `t ∈ G` with `[K : K ∩ t K t⁻¹]` finite, and let `s j ∈ H` with
`s_j x_j K = x_j t K`. Suppose, for an injective function `r` of `j` to a partial order, that
`x_j K t` meets `H x_m K` only if `r m ≤ r j`, and that `x_j k t ∈ H x_j K` for `k ∈ K` only if
`k ∈ (K ∩ x_j⁻¹ H x_j) · t K t⁻¹`. Then the characteristic polynomial of `[K t K]` on the
`K`-invariants is the product over `j` of
`X - [H ∩ x_j K x_j⁻¹ : H ∩ x_j K x_j⁻¹ ∩ (x_j t) K (x_j t)⁻¹] χ(s_j)`. -/
theorem IntertwiningMap.charpoly_doubleCosetOperator {A G V ι α : Type*} [CommRing A] [Group G]
    [AddCommGroup V] [Module A V] [Fintype ι] [PartialOrder α] {H K : Subgroup G}
    {ρ : Representation A G V} {χ : H →* Aˣ}
    (l : IntertwiningMap (ρ.comp H.subtype) (ofLinearCharacter χ)) {x : ι → G} {t : G}
    (hl : Function.Bijective fun (v : invariants (ρ.comp K.subtype)) j ↦ l (ρ (x j) v))
    (hx : Function.Surjective fun j ↦ DoubleCoset.mk H K (x j))
    [(ConjAct.toConjAct t • K).IsFiniteRelIndex K] {s : ι → H}
    (hs : ∀ j, ((s j * x j : G) : G ⧸ K) = (x j * t : G)) {r : ι → α} (hr : Function.Injective r)
    (hle : ∀ j m, ∀ k ∈ K,
      DoubleCoset.mk H K (x m) = DoubleCoset.mk H K (x j * k * t) → r m ≤ r j)
    (heq : ∀ j, ∀ k ∈ K, DoubleCoset.mk H K (x j) = DoubleCoset.mk H K (x j * k * t) →
      ∃ b ∈ K, x j * b * (x j)⁻¹ ∈ H ∧ b⁻¹ * k ∈ ConjAct.toConjAct t • K)
    [Module.Free A (invariants (ρ.comp K.subtype))]
    [Module.Finite A (invariants (ρ.comp K.subtype))]
    {U : Module.End A (invariants (ρ.comp K.subtype))}
    (hU : ∀ v, (U v : V) = ρ.doubleCosetOperator K t v) :
    U.charpoly = ∏ j, (X - C (((ConjAct.toConjAct (x j * t) • K).relIndex
      (H ⊓ ConjAct.toConjAct (x j) • K) : A) * χ (s j))) := by
  classical
  -- A linear extension of the partial order has the same properties.
  let r' : ι → LinearExtension α := TauCeti.linearExtensionEquiv ∘ r
  have hr' : Function.Injective r' := TauCeti.linearExtensionEquiv.injective.comp hr
  let L : invariants (ρ.comp K.subtype) →ₗ[A] (ι → A) :=
    LinearMap.pi fun j ↦ l.toLinearMap ∘ₗ ρ (x j) ∘ₗ Submodule.subtype _
  have hL (v j) : L v j = l (ρ (x j) v) := by simp [L]
  let e : invariants (ρ.comp K.subtype) ≃ₗ[A] (ι → A) :=
    LinearEquiv.ofBijective L (by simpa only [← hL] using hl)
  have he (v j) : e v j = l (ρ (x j) v) := by simp [e, hL]
  -- `w m` is the invariant vector with `l (ρ(x j) (w m)) = 1` for `j = m` and `0` otherwise.
  let w (m : ι) : invariants (ρ.comp K.subtype) := e.symm (Pi.single m 1)
  have hw (m) : ∀ k ∈ K, ρ k (w m : V) = w m :=
    fun k hk ↦ (mem_invariants _ _).1 (w m).property ⟨k, hk⟩
  have hw' (m j) : l (ρ (x j) (w m)) = (Pi.single m 1 : ι → A) j := by
    rw [← he, e.apply_symm_apply]
  -- `l (ρ(g) (w m))` vanishes for `g` outside `H x_m K`.
  have hzero (m) {g : G} (hg : DoubleCoset.mk H K (x m) ≠ DoubleCoset.mk H K g) :
      l (ρ g (w m)) = 0 := by
    obtain ⟨n, hn⟩ := hx (DoubleCoset.mk H K g)
    obtain ⟨h, hh⟩ := TauCeti.exists_mk_mul_eq_of_doubleCosetMk_eq hn
    rw [l.apply_apply_eq_of_mk_mul_eq (hw m) hh, hw',
      Pi.single_eq_of_ne (by rintro rfl; exact hg hn), map_zero]
  set M := LinearMap.toMatrix (Pi.basisFun A ι) (Pi.basisFun A ι) (e.conj U)
  have hM (j m) : M j m = l (ρ (x j) (ρ.doubleCosetOperator K t (w m))) := by
    rw [← hU, ← he]
    simp [M, w]
  have hentry (j m) (hjm : r' j ≤ r' m) : M j m =
      ((ConjAct.toConjAct (x j * t) • K).relIndex (H ⊓ ConjAct.toConjAct (x j) • K) : A) *
        χ (s j) * (Pi.single m 1 : ι → A) j := by
    rw [hM, l.apply_apply_doubleCosetOperator_apply
      (mem_weightSpace_comp_subgroup_subtype_one_iff.2 (hw m)) (hs j) (fun h hh ↦ ?_)
      (fun k hk hkt ↦ hzero m fun hmk ↦ ?_), hw', ofLinearCharacter_apply, nsmul_eq_mul, mul_assoc]
    · -- `h` fixes `l (ρ(x j) (w m))`, as `h x_j K = x_j K`.
      have h₁ := l.apply_apply_eq_of_mk_mul_eq (hw m) (h := h) (y := x j) (g := x j) <|
        QuotientGroup.eq.2 <| by
          simpa [mul_assoc] using K.inv_mem (Subgroup.mem_conjAct_smul_iff.1 hh)
      rw [ofLinearCharacter_apply] at h₁
      rw [ofLinearCharacter_apply, ofLinearCharacter_apply, mul_left_comm, ← h₁]
    · obtain rfl := hr' (hjm.antisymm (TauCeti.monotone_linearExtensionEquiv (hle j m k hk hmk)))
      obtain ⟨b, hb, hbH, hbk⟩ := heq _ k hk hmk
      exact hkt b hb hbH hbk
  have hT : M.BlockTriangular (OrderDual.toDual ∘ r') := fun j m hjm ↦ by
    have hjm' : r' j < r' m := OrderDual.toDual_lt_toDual.1 hjm
    rw [hentry j m hjm'.le, Pi.single_eq_of_ne (by rintro rfl; exact lt_irrefl _ hjm'), mul_zero]
  rw [← LinearEquiv.charpoly_conj e, ← LinearMap.charpoly_toMatrix _ (Pi.basisFun A ι),
    hT.charpoly_eq_prod_diag (OrderDual.toDual.injective.comp hr')]
  refine Finset.prod_congr rfl fun j _ ↦ ?_
  rw [hentry j j le_rfl, Pi.single_eq_same, mul_one]

end Representation
