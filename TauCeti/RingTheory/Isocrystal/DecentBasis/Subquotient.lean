/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.Quotient.Basic
public import TauCeti.RingTheory.Isocrystal.DecentBasis.Fiber
import Mathlib.LinearAlgebra.LinearIndependent.Lemmas
import TauCeti.InformationTheory.Coding.InformationSet

/-!
# Decent bases of stable subspaces and quotients

Let `L` be a field with a ring endomorphism `σ`, let `Φ : N →ₛₗ[σ] N` be a `σ`-semilinear map
and let `e` be a finite *decent basis* of `N`: `Φ ^ r (e i) = π ^ (a i) • e i` for integers
`a i` and some `π ∈ L`. This file shows that every subspace `W` of `N` stable under `Φ ^ r`
again has a decent basis with exponents among the `a i`, and that so does the quotient `N ⧸ W`
when `W` is stable under `Φ`.

For the subspace, choose a set `s` of coordinates on which restriction is a linear isomorphism
`W ≃ (s → L)` (an information set of `W`), and let `b j` be the vector of `W` whose
`s`-coordinates are those of the `j`-th standard basis vector. In coordinates, `Φ ^ r` applies
`σ ^ r` and multiplies the `i`-th coordinate by `π ^ (a i)`. Since `σ ^ r` fixes `0` and `1`, the
vectors `Φ ^ r (b j)` and `π ^ (a j) • b j` of `W` have the same `s`-coordinates, so they are
equal. No valuation is needed for this step. For the quotient, the images of some of the `e i`
form a basis, and `Φ ^ r` acts on each of them by `π ^ (a i)`. For a `Φ`-stable `W`, the
restriction `Φ.restrict hW` and the induced map `W.mapQ W Φ hW` are the Frobenii of the
sub-isocrystal `TauCeti.FiniteIsocrystal.sub` and the quotient isocrystal
`TauCeti.FiniteIsocrystal.quotient`.

In the motivating case `L` is the completion of the maximal unramified extension of `ℚ_p`,
`σ` is its arithmetic Frobenius, `π = p` and `K = ℚ_{p^r}` is the subfield fixed by `σ ^ r`. For
`N = V ⊗ L` with Frobenius `ρ(b) σ` and `b` decent of period `r`, the decent fibre of `N` is
`V ⊗ ℚ_{p^r}`, and the results say that every Frobenius-stable subspace `D'` of `N`, a
subobject tested for weak admissibility, is defined over the single field `ℚ_{p^r}`:
`D' = L ⊗ (D' ∩ (V ⊗ ℚ_{p^r}))`. On the subcategory of isocrystals with a decent basis of
period `r`, Chen's fibre functor `ω_r` (`LinearMap.decentFiber`) sends a subobject `N'` to
`N' ∩ ω_r(N)` and a quotient `N ⧸ N'` to the image of `ω_r(N)`. So it carries the short exact
sequence `0 → N' → N → N ⧸ N' → 0` to a short exact sequence of `ℚ_{p^r}`-vector spaces.

## Main results

* `LinearMap.exists_basis_iterate_eq_of_mapsTo`: a subspace stable under `Φ ^ r` has a decent
  basis whose coordinate functionals are coordinates of `e`.
* `LinearMap.span_inf_decentFiber_eq`: a subspace stable under `Φ ^ r` is the `L`-span of its
  intersection with the decent fibre.
* `LinearMap.map_subtype_decentFiber_restrict` and
  `LinearMap.isBaseChange_decentFiber_restrict`: for a subspace `W` stable under `Φ`, the decent
  fibre of the restriction of `Φ` to `W` is `W ∩ ω_r(N)`, and `W` is its scalar extension.
* `LinearMap.exists_basis_mapQ_iterate_eq`: the quotient by a `Φ`-stable subspace has a decent
  basis formed by images of vectors of `e`.
* `LinearMap.map_mkQ_decentFiber` and `LinearMap.isBaseChange_decentFiber_mapQ`: the decent fibre
  of the quotient is the image of `ω_r(N)`, and the quotient is its scalar extension.

## References

* M. Chen, *Composantes connexes géométriques de la tour des espaces de modules de groupes
  p-divisibles*, Ann. Sci. Éc. Norm. Supér. 47 (2014), §3.1 and the proof of Théorème 5.0.6(1).
* I. Gleason, D. G. Lim and Y. Xu, *The connected components of affine Deligne–Lusztig
  varieties*, arXiv:2208.07195v3, §5.1 and the proof of Theorem 5.8(1).
-/

public section

open Module

namespace LinearMap

variable {L N : Type*} [Field L] [AddCommGroup N] [Module L N] {σ : L →+* L}
  {Φ : N →ₛₗ[σ] N} {π : L} {r : ℕ} {ι : Type*} [Finite ι] {e : Basis ι L N} {a : ι → ℤ}
  {W : Submodule L N}

/-- A subspace `W` has a basis indexed by a set `s` of coordinates of the finite basis `e`, whose
coordinate functionals are the `e`-coordinates at `s`. -/
private theorem exists_basis_repr_eq (e : Basis ι L N) (W : Submodule L N) :
    ∃ (s : Set ι) (b : Basis s L W), ∀ (x : W) (j : s), b.repr x j = e.repr x j := by
  obtain ⟨s, -, hs⟩ := TauCeti.exists_isInformationSet (W.map e.equivFun.toLinearMap)
  refine ⟨s, (Pi.basisFun L s).map ((e.equivFun.submoduleMap W).trans hs.equiv).symm,
    fun x j ↦ ?_⟩
  simp

/-- **Decent bases of stable subspaces.** If `Φ ^ r (e i) = π ^ (a i) • e i` on a finite basis
`e`, every subspace `W` stable under `Φ ^ r` has a basis `b`, indexed by a set `s`
of indices of `e`, with `Φ ^ r (b j) = π ^ (a j) • b j`. Its coordinate functionals are the
`e`-coordinates at `s`. -/
theorem exists_basis_iterate_eq_of_mapsTo (he : ∀ i, Φ^[r] (e i) = π ^ a i • e i)
    (hW : ∀ x ∈ W, Φ^[r] x ∈ W) :
    ∃ (s : Set ι) (b : Basis s L W), (∀ (x : W) (j : s), b.repr x j = e.repr x j) ∧
      ∀ j : s, Φ^[r] (b j : N) = π ^ a j • (b j : N) := by
  classical
  obtain ⟨s, b, hb⟩ := exists_basis_repr_eq e W
  refine ⟨s, b, hb, fun j ↦ ?_⟩
  have hbj (i : s) : e.repr (b j : N) i = if j = i then 1 else 0 := by
    rw [← hb, b.repr_self, Finsupp.single_apply]
  -- `Φ ^ r (b j)` and `π ^ (a j) • b j` lie in `W` and have the same `s`-coordinates.
  have h : (⟨Φ^[r] (b j), hW _ (b j).property⟩ : W) = π ^ a j • b j :=
    b.repr.injective <| Finsupp.ext fun i ↦ by
      rw [hb, hb, Submodule.coe_smul, map_smul, Finsupp.smul_apply, repr_iterate he, hbj,
        smul_eq_mul]
      split_ifs with h
      · rw [← h, iterate_map_one, one_mul, mul_one]
      · rw [iterate_map_zero, zero_mul, mul_zero]
  exact congrArg Subtype.val h

variable (K : Type*) [CommRing K] [Module K N] [Algebra K L] [IsScalarTower K L N]

/-- **Descent of stable subspaces.** If `Φ ^ r (e i) = π ^ (a i) • e i` on a finite basis `e`,
every subspace `W` stable under `Φ ^ r` is spanned over `L` by its intersection
with the decent fibre. For an isocrystal `V ⊗ L` with decent Frobenius, this says that every
Frobenius-stable subspace is defined over `ℚ_{p^r}`. -/
theorem span_inf_decentFiber_eq (he : ∀ i, Φ^[r] (e i) = π ^ a i • e i)
    (hW : ∀ x ∈ W, Φ^[r] x ∈ W) :
    Submodule.span L ((W.restrictScalars K ⊓ Φ.decentFiber K π r : Submodule K N) : Set N) =
      W := by
  refine le_antisymm (Submodule.span_le.2 fun x hx ↦ hx.1) ?_
  obtain ⟨s, b, -, hbr⟩ := exists_basis_iterate_eq_of_mapsTo he hW
  have hW' : Submodule.span L (Set.range fun j ↦ (b j : N)) = W := by
    rw [show (Set.range fun j ↦ (b j : N)) = W.subtype '' Set.range b from Set.range_comp _ _,
      ← Submodule.map_span, b.span_eq, Submodule.map_top, Submodule.range_subtype]
  conv_lhs => rw [← hW']
  exact Submodule.span_mono <| Set.range_subset_iff.2 fun j ↦
    ⟨(b j).property, mem_decentFiber_of_iterate_eq (hbr j)⟩

variable {Γ₀ : Type*} [LinearOrderedCommGroupWithZero Γ₀] {v : Valuation L Γ₀}

section Stable

variable (hW : ∀ x ∈ W, Φ x ∈ W)
include hW

/-- The restriction of `Φ` to a `Φ`-stable subspace `W` has a decent basis: one indexed by a
set `s` of indices of `e`, with the same exponents `a j`, whose coordinate functionals are the
`e`-coordinates at `s`. -/
private theorem exists_basis_restrict_iterate_eq (he : ∀ i, Φ^[r] (e i) = π ^ a i • e i) :
    ∃ (s : Set ι) (b : Basis s L W), (∀ (x : W) (j : s), b.repr x j = e.repr x j) ∧
      ∀ j : s, (Φ.restrict hW)^[r] (b j) = π ^ a j • b j := by
  obtain ⟨s, b, hb, hbr⟩ := exists_basis_iterate_eq_of_mapsTo he
    (Set.MapsTo.iterate (f := Φ) (s := W) (fun x hx ↦ hW x hx) r)
  have hsc : Function.Semiconj ((↑) : W → N) (Φ.restrict hW) Φ := fun _ ↦ rfl
  exact ⟨s, b, hb, fun j ↦ Subtype.ext <| (hsc.iterate_right r (b j)).trans (hbr j)⟩

/-- **The decent fibre of a subobject.** Let `W` be a `Φ`-stable subspace. If `N` has a finite
basis `e` with `Φ ^ r (e i) = π ^ (a i) • e i`, `σ` preserves a valuation `v` with `v π ≠ 1` and
every element of `L` fixed by `σ ^ r` comes from `K`, then the decent fibre of the restriction of
`Φ` to `W` is, inside `N`, the intersection of `W` with the decent fibre of `Φ`. -/
theorem map_subtype_decentFiber_restrict (hv : ∀ x, v (σ x) = v x) (hπ : π ≠ 0)
    (hvπ : v π ≠ 1) (hK : ∀ x, σ^[r] x = x → x ∈ Set.range (algebraMap K L))
    (he : ∀ i, Φ^[r] (e i) = π ^ a i • e i) :
    ((Φ.restrict hW).decentFiber K π r).map (W.subtype.restrictScalars K) =
      W.restrictScalars K ⊓ Φ.decentFiber K π r := by
  refine le_antisymm (le_inf ?_ (map_decentFiber_le W.subtype fun _ ↦ rfl)) ?_
  · rintro _ ⟨x, -, rfl⟩
    exact x.property
  obtain ⟨s, b, hb, hbr⟩ := exists_basis_restrict_iterate_eq hW he
  rintro x ⟨hxW, hx⟩
  rw [decentFiber_eq_span_range hv hπ hvπ hK he, SetLike.mem_coe,
    e.mem_span_range_iff_forall_repr_mem] at hx
  refine ⟨⟨x, hxW⟩, ?_, rfl⟩
  rw [decentFiber_eq_span_range hv hπ hvπ hK hbr, SetLike.mem_coe,
    b.mem_span_range_iff_forall_repr_mem]
  exact fun j ↦ hb _ j ▸ hx j

/-- **Scalar extension of the decent fibre of a subobject.** Let `W` be a `Φ`-stable subspace. If
`N` has a finite basis `e` with `Φ ^ r (e i) = π ^ (a i) • e i`, `σ` preserves a valuation `v`
with `v π ≠ 1` and every element of `L` fixed by `σ ^ r` comes from `K`, then
`L ⊗[K] ω_r(W) → W` is an isomorphism for the decent fibre `ω_r(W)` of the restriction of `Φ`. -/
theorem isBaseChange_decentFiber_restrict (hv : ∀ x, v (σ x) = v x) (hπ : π ≠ 0)
    (hvπ : v π ≠ 1) (hK : ∀ x, σ^[r] x = x → x ∈ Set.range (algebraMap K L))
    (he : ∀ i, Φ^[r] (e i) = π ^ a i • e i) :
    IsBaseChange L ((Φ.restrict hW).decentFiber K π r).subtype := by
  obtain ⟨s, b, -, hbr⟩ := exists_basis_restrict_iterate_eq hW he
  exact isBaseChange_decentFiber_subtype hv hπ hvπ hK hbr

omit [Finite ι] in
/-- **Decent bases of quotients.** If `Φ ^ r (e i) = π ^ (a i) • e i` on a basis `e` and
`W` is stable under `Φ`, then for some set `t` of indices of `e` the images of the `e j` with
`j ∈ t` form a basis of `N ⧸ W`, on which the `r`-th iterate of the map induced by `Φ` acts by
`π ^ (a j)`. -/
theorem exists_basis_mapQ_iterate_eq (he : ∀ i, Φ^[r] (e i) = π ^ a i • e i) :
    ∃ (t : Set ι) (c : Basis t L (N ⧸ W)), (∀ j : t, c j = W.mkQ (e j)) ∧
      ∀ j : t, (W.mapQ W Φ hW)^[r] (c j) = π ^ a j • c j := by
  obtain ⟨t, -, -, hspan, hli⟩ := exists_linearIndepOn_extension (v := W.mkQ ∘ e)
    (linearIndepOn_empty L _) (Set.empty_subset Set.univ)
  have hli' : LinearIndependent L fun j : t ↦ W.mkQ (e j) := hli.linearIndependent
  have htop : ⊤ ≤ Submodule.span L (Set.range fun j : t ↦ W.mkQ (e j)) := by
    have h : Submodule.span L (Set.range (W.mkQ ∘ e)) = ⊤ := by
      rw [Set.range_comp, ← Submodule.map_span, e.span_eq, Submodule.map_top,
        Submodule.range_mkQ]
    rw [← h, Submodule.span_le, ← Set.image_univ]
    rwa [Set.image_eq_range _ t] at hspan
  have hsc : Function.Semiconj W.mkQ Φ (W.mapQ W Φ hW) := fun _ ↦ rfl
  refine ⟨t, Basis.mk hli' htop, fun j ↦ Basis.mk_apply _ _ _, fun j ↦ ?_⟩
  rw [Basis.mk_apply, ← hsc.iterate_right r, he, map_smul]

/-- **The decent fibre of a quotient.** Let `W` be a `Φ`-stable subspace. If `N` has a finite
basis `e` with `Φ ^ r (e i) = π ^ (a i) • e i`, `σ` preserves a valuation `v` with `v π ≠ 1` and
every element of `L` fixed by `σ ^ r` comes from `K`, then the decent fibre of the map induced by
`Φ` on `N ⧸ W` is the image of the decent fibre of `Φ`. -/
theorem map_mkQ_decentFiber (hv : ∀ x, v (σ x) = v x) (hπ : π ≠ 0) (hvπ : v π ≠ 1)
    (hK : ∀ x, σ^[r] x = x → x ∈ Set.range (algebraMap K L))
    (he : ∀ i, Φ^[r] (e i) = π ^ a i • e i) :
    (Φ.decentFiber K π r).map (W.mkQ.restrictScalars K) =
      (W.mapQ W Φ hW).decentFiber K π r := by
  refine le_antisymm (map_decentFiber_le W.mkQ fun _ ↦ rfl) ?_
  obtain ⟨t, c, hc, hcr⟩ := exists_basis_mapQ_iterate_eq hW he
  rw [decentFiber_eq_span_range hv hπ hvπ hK hcr, Submodule.span_le]
  rintro _ ⟨j, rfl⟩
  exact ⟨e j, mem_decentFiber_of_iterate_eq (he j), (hc j).symm⟩

/-- **Scalar extension of the decent fibre of a quotient.** Let `W` be a `Φ`-stable subspace. If
`N` has a finite basis `e` with `Φ ^ r (e i) = π ^ (a i) • e i`, `σ` preserves a valuation `v`
with `v π ≠ 1` and every element of `L` fixed by `σ ^ r` comes from `K`, then
`L ⊗[K] ω_r(N ⧸ W) → N ⧸ W` is an isomorphism for the decent fibre `ω_r(N ⧸ W)` of the map
induced by `Φ`. -/
theorem isBaseChange_decentFiber_mapQ (hv : ∀ x, v (σ x) = v x) (hπ : π ≠ 0) (hvπ : v π ≠ 1)
    (hK : ∀ x, σ^[r] x = x → x ∈ Set.range (algebraMap K L))
    (he : ∀ i, Φ^[r] (e i) = π ^ a i • e i) :
    IsBaseChange L ((W.mapQ W Φ hW).decentFiber K π r).subtype := by
  obtain ⟨t, c, -, hcr⟩ := exists_basis_mapQ_iterate_eq hW he
  exact isBaseChange_decentFiber_subtype hv hπ hvπ hK hcr

end Stable

end LinearMap
