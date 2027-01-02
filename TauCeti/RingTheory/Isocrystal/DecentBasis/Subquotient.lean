/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.Quotient.Basic
public import TauCeti.LinearAlgebra.Submodule.FieldOfDefinition
public import TauCeti.RingTheory.Isocrystal.DecentBasis.Fiber
import TauCeti.GroupTheory.GroupAction.Hom
import TauCeti.LinearAlgebra.Basis.Basic
import TauCeti.InformationTheory.Coding.InformationSet
import TauCeti.LinearAlgebra.LinearIndependent.Extend
import TauCeti.LinearAlgebra.LinearMap.Ker
import TauCeti.LinearAlgebra.LinearMap.Semiconj

/-!
# Decent bases of stable subspaces and quotients

Let `L` be a field with a ring endomorphism `σ`, let `Φ : N →ₛₗ[σ] N` be a `σ`-semilinear map
and let `e` be a *decent basis* of `N`: `Φ ^ r (e i) = π ^ (a i) • e i` for integers `a i` and some
`π ∈ L`. It is assumed finite in the results on subspaces. This file shows that every subspace `W`
of `N` stable under `Φ ^ r` again has a decent basis with exponents among the `a i`, and that so
does the quotient `N ⧸ W` when `W` is stable under `Φ`.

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

* `LinearMap.exists_basis_iterate_eq_of_mapsTo`: if `Φ ^ r` is diagonal in the basis `e`, it is
  diagonal in a basis of each subspace that is stable under `Φ ^ r`, with coordinate functionals
  that are coordinates of `e`. `LinearMap.exists_basis_restrict_iterate_eq` states this for the
  restriction of `Φ` to a `Φ`-stable subspace.
* `LinearMap.HasNewtonSlopes.exists_set_restrict`: the Newton slopes of a `Φ`-stable subspace are
  a subfamily of those of `N`.
* `LinearMap.HasNewtonSlopes.exists_submodule_restrict`: conversely, a subfamily with no
  slope in common with its complement is the family of Newton slopes of a `Φ`-stable subspace.
* `LinearMap.HasNewtonSlopes.exists_basis_forall_isDefinedOver`: in the coordinates of one basis,
  all subspaces stable under a certain `Φ ^ r` are defined over the fixed field of `σ ^ r`.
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

/-- **Eigenbases of stable subspaces.** If `Φ ^ r (e i) = d i • e i` on a finite basis `e`, every
subspace `W` stable under `Φ ^ r` has a basis `b`, indexed by a set `s` of indices of `e`, with
`Φ ^ r (b j) = d j • b j`. Its coordinate functionals are the `e`-coordinates at `s`. For
`d i = π ^ a i` these are decent bases. -/
theorem exists_basis_iterate_eq_of_mapsTo {d : ι → L} (he : ∀ i, Φ^[r] (e i) = d i • e i)
    (hW : ∀ x ∈ W, Φ^[r] x ∈ W) :
    ∃ (s : Set ι) (b : Basis s L W), (∀ (x : W) (j : s), b.repr x j = e.repr x j) ∧
      ∀ j : s, Φ^[r] (b j : N) = d j • (b j : N) := by
  classical
  obtain ⟨s, b, hb⟩ := e.exists_basis_submodule_repr_eq W
  refine ⟨s, b, hb, fun j ↦ ?_⟩
  have hbj (i : s) : e.repr (b j : N) i = if j = i then 1 else 0 := by
    rw [← hb, b.repr_self, Finsupp.single_apply]
    exact if_congr eq_comm rfl rfl
  -- `Φ ^ r (b j)` and `d j • b j` lie in `W` and have the same `s`-coordinates.
  have h : (⟨Φ^[r] (b j), hW _ (b j).property⟩ : W) = d j • b j :=
    b.repr.injective <| Finsupp.ext fun i ↦ by
      rw [hb, hb, repr_iterate _ fun i _ ↦ he i]
      simp only [hbj, Submodule.coe_smul, map_smul, _root_.smul_apply]
      split_ifs with h <;> simp [h, iterate_map_one, iterate_map_zero]
  exact congrArg Subtype.val h

omit [Finite ι] in
/-- Call `i` and `j` equivalent if `σ ^ r (u) * π ^ a i = π ^ a j * u` for some `u ≠ 0`, that is, if
the lines on which `Φ ^ r` acts by `π ^ a i` and by `π ^ a j` are isomorphic. The function `q` picks
one index in each equivalence class. -/
private theorem exists_representative_exponent (σ : L →+* L) (π : L) (r : ℕ) (a : ι → ℤ) :
    ∃ q : ι → ι, (∀ i, ∃ u ≠ 0, σ^[r] u * π ^ a i = π ^ a (q i) * u) ∧
      ∀ i j u, u ≠ 0 → σ^[r] u * π ^ a (q i) = π ^ a (q j) * u → q i = q j := by
  let S : Setoid ι :=
    { r i j := ∃ u ≠ 0, σ^[r] u * π ^ a i = π ^ a j * u
      iseqv :=
        { refl i := ⟨1, one_ne_zero, by simp [iterate_map_one]⟩
          symm := by
            rintro i j ⟨u, hu, h⟩
            refine ⟨u⁻¹, inv_ne_zero hu, ?_⟩
            have hu' : σ^[r] u ≠ 0 := by
              rw [← RingHom.coe_pow]
              exact (map_ne_zero _).2 hu
            rw [← RingHom.coe_pow] at h hu' ⊢
            rw [map_inv₀]
            field_simp
            linear_combination -h
          trans := by
            rintro i j k ⟨u, hu, h⟩ ⟨u', hu', h'⟩
            refine ⟨u * u', mul_ne_zero hu hu', ?_⟩
            rw [iterate_map_mul]
            linear_combination σ^[r] u' * h + u * h' } }
  refine ⟨fun i ↦ (Quotient.mk S i).out, fun i ↦ S.symm (Quotient.mk_out i), fun i j u hu h ↦ ?_⟩
  exact congrArg Quotient.out (Quotient.out_equiv_out.1 ⟨u, hu, h⟩)

/-- **A rational structure for all stable subspaces.** If `Φ` has Newton slopes with respect to
`π ≠ 0`, then for some `r > 0` and some basis `e` of `N`, every subspace of `N` stable under
`Φ ^ r`, in particular every `Φ`-stable one, is defined over the fixed field of `σ ^ r` in the
coordinates of `e`. No valuation on `L` is needed. -/
theorem HasNewtonSlopes.exists_basis_forall_isDefinedOver {t : ι → ℚ} (hπ : π ≠ 0)
    (h : Φ.HasNewtonSlopes π t) :
    ∃ (r : ℕ) (e : Basis ι L N), 0 < r ∧ ∀ W : Submodule L N, (∀ x ∈ W, Φ^[r] x ∈ W) →
      (W.map e.equivFun.toLinearMap).IsDefinedOver ((σ ^ r).eqLocusField (RingHom.id L)) := by
  obtain ⟨e, r, a, hr, -, he⟩ := hasNewtonSlopes_iff.1 h
  -- Rescale the decent basis `e` so that `Φ ^ r` acts by the same power of `π` on basis vectors
  -- which span isomorphic lines.
  obtain ⟨q, hex, hinj⟩ := exists_representative_exponent σ π r a
  choose u hu hq using hex
  let f : Basis ι L N := e.isUnitSMul fun i ↦ (hu i).isUnit
  have hf (i) : Φ^[r] (f i) = π ^ a (q i) • f i := by
    rw [Basis.isUnitSMul_apply, TauCeti.iterate_map_smulₛₗ, he, smul_smul, smul_smul, hq]
  refine ⟨r, f, hr, fun W hW ↦ ?_⟩
  obtain ⟨s, b, -, hb⟩ := exists_basis_iterate_eq_of_mapsTo hf hW
  rw [← b.span_range_coe, Submodule.map_span, ← Set.range_comp]
  refine Submodule.isDefinedOver_span (Set.range_subset_iff.2 fun j i _ ↦ ?_)
  simp only [Function.comp_apply, LinearEquiv.coe_toLinearMap, Basis.equivFun_apply,
    SetLike.mem_coe, RingHom.mem_eqLocusField, RingHom.id_apply, RingHom.coe_pow]
  -- A nonzero coordinate of `b j` at `f i` forces `i` and `j` to be equivalent.
  have hz := repr_iterate (e := f) (b j) (fun i _ ↦ hf i) i
  rw [hb, map_smul, smul_apply, smul_eq_mul] at hz
  by_cases h0 : f.repr (b j) i = 0
  · rw [h0, iterate_map_zero]
  · rw [hinj i j _ h0 hz.symm] at hz
    exact (mul_left_cancel₀ (zpow_ne_zero _ hπ) (hz.trans (mul_comm _ _))).symm

/-- **Stable subspaces with prescribed slopes.** Let `π ≠ 0`, let `σ` preserve a valuation `v` with
`v π ≠ 1`, and let `Φ` have Newton slopes `t`. If no slope `t i` with `i ∉ s` equals a slope `t j`
with `j ∈ s`, then some `Φ`-stable subspace has Newton slopes `t j` for `j ∈ s`. -/
theorem HasNewtonSlopes.exists_submodule_restrict {Γ₀ : Type*} [LinearOrderedCommGroupWithZero Γ₀]
    {v : Valuation L Γ₀} (hv : ∀ x, v (σ x) = v x) (hπ : π ≠ 0) (hvπ : v π ≠ 1) {t : ι → ℚ}
    (h : Φ.HasNewtonSlopes π t) {s : Set ι} (hs : ∀ i ∉ s, ∀ j ∈ s, t i ≠ t j) :
    ∃ (W : Submodule L N) (hW : ∀ x ∈ W, Φ x ∈ W),
      (Φ.restrict hW).HasNewtonSlopes π fun j : s ↦ t j := by
  have := Fintype.ofFinite ι
  obtain ⟨e, r, a, hr, ha, he⟩ := hasNewtonSlopes_iff.1 h
  -- Take the span of the vectors `e j` with `j ∈ s` of a decent basis.
  have hli : LinearIndependent L fun j : s ↦ e j :=
    e.linearIndependent.comp _ Subtype.val_injective
  have hW : Submodule.span L (Set.range fun j : s ↦ e j) ≤
      (Submodule.span L (Set.range fun j : s ↦ e j)).comap Φ := by
    refine Submodule.span_le.2 (Set.range_subset_iff.2 fun k ↦ ?_)
    rw [SetLike.mem_coe, Submodule.mem_comap, ← e.sum_repr (Φ (e k))]
    refine sum_mem fun j _ ↦ ?_
    by_cases hj : j ∈ s
    · exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨⟨j, hj⟩, rfl⟩)
    · have hjk : a j ≠ a k := fun hjk ↦ hs j hj k k.property <| by
        have := congrArg (Int.cast (R := ℚ)) hjk
        rwa [ha, ha, mul_right_inj' (by positivity)] at this
      have h0 := basis_toMatrix_comp_eq_zero_of_iterate_eq hv hπ hvπ he hjk
      rw [Basis.toMatrix_apply, Function.comp_apply] at h0
      simp [h0]
  refine ⟨_, hW, hasNewtonSlopes_iff.2
    ⟨Basis.span hli, r, fun j ↦ a j, hr, fun j ↦ ha j, fun j ↦ ?_⟩⟩
  refine Subtype.ext (((semiconj_subtype_restrict hW).iterate_right r _).trans ?_)
  rw [Submodule.coe_subtype, Submodule.coe_smul, Basis.span_apply hli j]
  exact he j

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

/-- If `Φ ^ r` is diagonal on a finite basis `e`, with eigenvalues `d i`, the corresponding iterate
of the restriction of `Φ` to a `Φ`-stable subspace `W` is diagonal on a basis of `W`. This basis is
indexed by a set `s` of indices of `e`, with the same eigenvalues `d j`, and its coordinate
functionals are the `e`-coordinates at `s`. -/
theorem exists_basis_restrict_iterate_eq {d : ι → L} (he : ∀ i, Φ^[r] (e i) = d i • e i) :
    ∃ (s : Set ι) (b : Basis s L W), (∀ (x : W) (j : s), b.repr x j = e.repr x j) ∧
      ∀ j : s, (Φ.restrict hW)^[r] (b j) = d j • b j := by
  obtain ⟨s, b, hb, hbr⟩ := exists_basis_iterate_eq_of_mapsTo he
    (Set.MapsTo.iterate (f := Φ) (s := W) (fun x hx ↦ hW x hx) r)
  exact ⟨s, b, hb, fun j ↦ Subtype.ext <|
    ((semiconj_subtype_restrict hW).iterate_right r (b j)).trans (hbr j)⟩

/-- **Newton slopes of a subobject.** The Newton slopes of the restriction of `Φ` to a `Φ`-stable
subspace `W` are the members `t j`, for `j` in a set `s` of indices, of any finite tuple `t` of
Newton slopes of `Φ`. -/
theorem HasNewtonSlopes.exists_set_restrict {t : ι → ℚ} (h : Φ.HasNewtonSlopes π t) :
    ∃ s : Set ι, (Φ.restrict hW).HasNewtonSlopes π fun j : s ↦ t j := by
  obtain ⟨e, r, a, hr, ha, he⟩ := hasNewtonSlopes_iff.1 h
  obtain ⟨s, b, -, hb⟩ := exists_basis_restrict_iterate_eq hW he
  exact ⟨s, hasNewtonSlopes_iff.2 ⟨b, r, fun j ↦ a j, hr, fun j ↦ ha j, hb⟩⟩

/-- **The decent fibre of a subobject.** Let `W` be a `Φ`-stable subspace. If `N` has a finite
basis `e` with `Φ ^ r (e i) = π ^ (a i) • e i`, `σ` preserves a valuation `v` with `v π ≠ 1` and
every element of `L` fixed by `σ ^ r` comes from `K`, then the decent fibre of the restriction of
`Φ` to `W` is, inside `N`, the intersection of `W` with the decent fibre of `Φ`. -/
theorem map_subtype_decentFiber_restrict (hv : ∀ x, v (σ x) = v x) (hπ : π ≠ 0)
    (hvπ : v π ≠ 1) (hK : ∀ x, σ^[r] x = x → x ∈ Set.range (algebraMap K L))
    (he : ∀ i, Φ^[r] (e i) = π ^ a i • e i) :
    ((Φ.restrict hW).decentFiber K π r).map (W.subtype.restrictScalars K) =
      W.restrictScalars K ⊓ Φ.decentFiber K π r := by
  refine le_antisymm (le_inf ?_ (map_decentFiber_le W.subtype (semiconj_subtype_restrict hW))) ?_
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
  obtain ⟨t, hli, hspan⟩ := TauCeti.exists_linearIndepOn_span_image_eq (K := L) (W.mkQ ∘ e)
  have htop : ⊤ ≤ Submodule.span L (Set.range fun j : t ↦ (W.mkQ ∘ e) j) := by
    rw [← Set.image_eq_range (W.mkQ ∘ e) t, hspan, Set.range_comp, ← Submodule.map_span,
      e.span_eq, Submodule.map_top, Submodule.range_mkQ]
  refine ⟨t, Basis.mk hli.linearIndependent htop, fun j ↦ Basis.mk_apply _ _ _, fun j ↦ ?_⟩
  rw [Basis.mk_apply, Function.comp_apply, ← (W.semiconj_mkQ_mapQ Φ hW).iterate_right r, he,
    map_smul]

omit [Finite ι] in
/-- **The decent fibre of a quotient.** Let `W` be a `Φ`-stable subspace. If `N` has a
basis `e` with `Φ ^ r (e i) = π ^ (a i) • e i`, `σ` preserves a valuation `v` with `v π ≠ 1` and
every element of `L` fixed by `σ ^ r` comes from `K`, then the decent fibre of the map induced by
`Φ` on `N ⧸ W` is the image of the decent fibre of `Φ`. -/
theorem map_mkQ_decentFiber (hv : ∀ x, v (σ x) = v x) (hπ : π ≠ 0) (hvπ : v π ≠ 1)
    (hK : ∀ x, σ^[r] x = x → x ∈ Set.range (algebraMap K L))
    (he : ∀ i, Φ^[r] (e i) = π ^ a i • e i) :
    (Φ.decentFiber K π r).map (W.mkQ.restrictScalars K) =
      (W.mapQ W Φ hW).decentFiber K π r := by
  refine le_antisymm (map_decentFiber_le W.mkQ (W.semiconj_mkQ_mapQ Φ hW)) ?_
  obtain ⟨t, c, hc, hcr⟩ := exists_basis_mapQ_iterate_eq hW he
  rw [decentFiber_eq_span_range hv hπ hvπ hK hcr, Submodule.span_le]
  rintro _ ⟨j, rfl⟩
  exact ⟨e j, mem_decentFiber_of_iterate_eq (he j), (hc j).symm⟩

omit [Finite ι] in
/-- **Scalar extension of the decent fibre of a quotient.** Let `W` be a `Φ`-stable subspace. If
`N` has a basis `e` with `Φ ^ r (e i) = π ^ (a i) • e i`, `σ` preserves a valuation `v`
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

omit [Finite ι] in
/-- A surjective linear map intertwining two semilinear maps gives the target a subfamily
of any tuple of Newton slopes of the source. -/
theorem HasNewtonSlopes.exists_set_of_surjective {P : Type*} [AddCommGroup P] [Module L P]
    {Ψ : P →ₛₗ[σ] P} {s : ι → ℚ} (hs : Φ.HasNewtonSlopes π s) {p : N →ₗ[L] P}
    (hp : Function.Surjective p) (h : Function.Semiconj p Φ Ψ) :
    ∃ t : Set ι, Ψ.HasNewtonSlopes π fun j : t ↦ s j := by
  have hk : ∀ x ∈ ker p, Φ x ∈ ker p := fun _ hx ↦
    map_mem_ker_of_comp_eq Φ (f' := Ψ) (LinearMap.ext fun x ↦ (h x).symm) hx
  obtain ⟨e, r, a, hr, ha, he⟩ := hasNewtonSlopes_iff.mp hs
  obtain ⟨t, b, -, hb⟩ := LinearMap.exists_basis_mapQ_iterate_eq hk he
  have ht := (hasNewtonSlopes_iff (s := fun j : t ↦ s j) (π := π)
    (Φ := (ker p).mapQ (ker p) Φ hk)).mpr
    ⟨b, r, fun j : t ↦ a j, hr, fun j ↦ ha j, hb⟩
  refine ⟨t, ht.of_linearEquiv (p.quotKerEquivOfSurjective hp) ?_⟩
  intro y
  induction y using Submodule.Quotient.induction_on with
  | _ x =>
    rw [Submodule.mapQ_apply, LinearMap.quotKerEquivOfSurjective_apply_mk,
      LinearMap.quotKerEquivOfSurjective_apply_mk, h x]

end LinearMap
