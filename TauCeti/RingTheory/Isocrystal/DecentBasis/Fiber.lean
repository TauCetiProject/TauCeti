/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.Dimension.StrongRankCondition
public import Mathlib.RingTheory.Flat.FaithfullyFlat.Basic
public import TauCeti.LinearAlgebra.Basis.RangeSpan
public import TauCeti.RingTheory.Isocrystal.DecentBasis
public import TauCeti.RingTheory.Isocrystal.StandardBlock
import TauCeti.RingTheory.TensorProduct.IsBaseChange

/-!
# The decent fibre of a semilinear map

Let `L` be a field with a ring endomorphism `σ`, let `π ∈ L`, and let `Φ : N →ₛₗ[σ] N` be a
`σ`-semilinear map of `L`-vector spaces. Let `K` be a commutative ring with an algebra map to `L`
and a compatible action on `N`. For `r : ℕ`, the *decent fibre* `Φ.decentFiber K π r` is the
`K`-span of the vectors `x` with `Φ ^ r x = π ^ c • x` for some integer `c`.

In the motivating case `L` is the completion of the maximal unramified extension of `ℚ_p`,
`σ` is its arithmetic Frobenius, `π = p`, and `K = ℚ_{p^r}` is the unramified extension of degree
`r`, the subfield of `L` fixed by `σ ^ r`. For an isocrystal `N` whose slopes have denominators
dividing `r`, a vector with `Φ ^ r x = p ^ c • x` lies in the part of `N` of slope `c / r`, and
the decent fibre is the `ℚ_{p^r}`-vector space `ω_r(N) = ⊕_λ {x ∈ N_λ | Φ ^ r x = p ^ (r λ) • x}`
of Chen. Chen's invariant-line criterion describes the crystalline monodromy group of an
admissible pair `(b, μ)` with `b` decent as the common stabilizer of certain lines in the decent
fibres of the representations of the group.

The normalization by `π ^ c` matters: for the rank-one isocrystal `Φ = p σ` no nonzero vector
satisfies `Φ ^ r x = x`, while the decent fibre is the line `ℚ_{p^r}`.

The main result is the scalar extension isomorphism for a *decent basis*, an `L`-basis `e` of `N`
with `Φ ^ r (e i) = π ^ (a i) • e i`. If `σ` preserves a valuation `v` with `v π ≠ 1` and every
element of `L` fixed by `σ ^ r` comes from `K`, then `e` is a `K`-basis of the decent fibre, so
`L ⊗[K] Φ.decentFiber K π r → N` is an isomorphism. For `N = V ⊗ L` with Frobenius `ρ(b) σ`
and `b` decent of period `r`, a basis of `V ⊗ ℚ_{p^r}` of eigenvectors of the Newton cocharacter
is such a basis, and the result identifies the decent fibre with `V ⊗ ℚ_{p^r}`.

For a pair of Frobenius-equivariant maps, `LinearMap.exact_decentFiberMap_iff` uses
naturality of scalar extension and faithfully flat descent to test exactness on the fibres.

## Main definitions

* `LinearMap.decentFiber K Φ π r`: the `K`-span of the vectors `x` with `Φ ^ r x = π ^ c • x`.
* `LinearMap.decentFiberMap`: the `K`-linear map of decent fibres induced by a morphism, that is,
  the decent fibre functor on morphisms.
* `LinearMap.decentFiberBasis`: for a decent basis `e` of `N`, the `K`-basis of the decent fibre
  with the same vectors.

## Main results

* `LinearMap.mem_decentFiber_of_iterate_eq`, `LinearMap.decentFiber_le_iff`: introduction and
  elimination for the decent fibre.
* `LinearMap.map_decentFiber_le`: a Frobenius-equivariant linear map sends decent fibres into
  decent fibres.
* `LinearMap.decentFiberMap_id`, `LinearMap.decentFiberMap_comp`: functoriality of the decent
  fibre.
* `LinearMap.span_decentFiber_eq_top`: if `N` has a decent basis, the decent fibre spans `N`.
* `LinearMap.eq_of_decentFiberMap_eq`: the decent fibre functor is faithful on spaces with a decent
  basis.
* `LinearMap.mapsTo_decentFiber`: if `σ` fixes `π` and preserves the scalars from `K`, the
  decent fibre is stable under `Φ`.
* `LinearMap.decentFiber_eq_span_range`: the decent fibre is the `K`-span of a decent basis.
* `LinearMap.isBaseChange_decentFiber_subtype`: the inclusion of the decent fibre into `N` is a
  base change from `K` to `L`, that is, `L ⊗[K] Φ.decentFiber K π r ≃ N`.
* `LinearMap.finrank_decentFiber`: the decent fibre has `K`-dimension `dim_L N`.
* `TauCeti.finrank_decentFiber_standardBlockFrobenius`: for the standard block `D(s, r)` and a
  multiple `n` of `r`, the decent fibre of period `n` has dimension `r`.

## References

* M. Chen, *Composantes connexes géométriques de la tour des espaces de modules de groupes
  p-divisibles*, Ann. Sci. Éc. Norm. Supér. 47 (2014), §3.1 and Définition 3.3.1.
* I. Gleason, D. G. Lim and Y. Xu, *The connected components of affine Deligne–Lusztig
  varieties*, arXiv:2208.07195v3, §5.1.
-/

public section

open Module

namespace LinearMap

variable {L N N' : Type*} [Field L] [AddCommGroup N] [Module L N] [AddCommGroup N'] [Module L N']
  {σ : L →+* L} (K : Type*) [CommRing K] [Module K N]

/-- The **decent fibre** of a `σ`-semilinear map `Φ` with respect to `π` and a period `r`: the
`K`-span of the vectors `x` with `Φ ^ r x = π ^ c • x` for some integer `c`. When `K` is the
subfield of `L` fixed by `σ ^ r` and `Φ` is the Frobenius of an isocrystal whose slopes have
denominators dividing `r`, it is the fibre `ω_r` of Chen. -/
def decentFiber (Φ : N →ₛₗ[σ] N) (π : L) (r : ℕ) : Submodule K N :=
  Submodule.span K {x | ∃ c : ℤ, Φ^[r] x = π ^ c • x}

variable {K} {Φ : N →ₛₗ[σ] N} {Φ' : N' →ₛₗ[σ] N'} {π : L} {r : ℕ}

/-- Unfolds `LinearMap.decentFiber`. -/
theorem decentFiber_def :
    Φ.decentFiber K π r = Submodule.span K {x | ∃ c : ℤ, Φ^[r] x = π ^ c • x} :=
  (rfl)

/-- A vector with `Φ ^ r x = π ^ c • x` lies in the decent fibre. -/
theorem mem_decentFiber_of_iterate_eq {x : N} {c : ℤ} (hx : Φ^[r] x = π ^ c • x) :
    x ∈ Φ.decentFiber K π r :=
  Submodule.subset_span ⟨c, hx⟩

/-- The decent fibre is the smallest `K`-submodule containing every vector `x` with
`Φ ^ r x = π ^ c • x`. -/
theorem decentFiber_le_iff {W : Submodule K N} :
    Φ.decentFiber K π r ≤ W ↔ ∀ x (c : ℤ), Φ^[r] x = π ^ c • x → x ∈ W := by
  simp only [decentFiber, Submodule.span_le, Set.subset_def, Set.mem_ofPred_eq,
    SetLike.mem_coe, forall_exists_index]

variable (K) in
/-- If `Φ ^ r (e i) = π ^ (a i) • e i` on a basis `e` of `N`, the decent fibre spans `N` over
`L`. -/
theorem span_decentFiber_eq_top {ι : Type*}
    {e : Basis ι L N} {a : ι → ℤ} (he : ∀ i, Φ^[r] (e i) = π ^ a i • e i) :
    Submodule.span L (Φ.decentFiber K π r : Set N) = ⊤ :=
  eq_top_iff.2 <| e.span_eq.ge.trans <| Submodule.span_mono <|
    Set.range_subset_iff.2 fun i ↦ mem_decentFiber_of_iterate_eq (he i)

variable [Algebra K L] [IsScalarTower K L N] [Module K N'] [IsScalarTower K L N']

/-- An `L`-linear map intertwining the semilinear maps `Φ` and `Φ'` sends the decent fibre of `Φ`
into the decent fibre of `Φ'`. -/
theorem map_decentFiber_le (f : N →ₗ[L] N') (hf : ∀ x, f (Φ x) = Φ' (f x)) :
    (Φ.decentFiber K π r).map (f.restrictScalars K) ≤ Φ'.decentFiber K π r := by
  rw [Submodule.map_le_iff_le_comap, decentFiber_le_iff]
  intro x c hx
  refine mem_decentFiber_of_iterate_eq (c := c) ?_
  rw [coe_restrictScalars, ← (Function.Semiconj.iterate_right hf r) x, hx, map_smul]

variable (K π r) in
/-- The `K`-linear map of decent fibres induced by an `L`-linear map `f` intertwining `Φ` and
`Φ'`: the decent fibre functor `ω_r` on morphisms. -/
def decentFiberMap (f : N →ₗ[L] N') (hf : ∀ x, f (Φ x) = Φ' (f x)) :
    Φ.decentFiber K π r →ₗ[K] Φ'.decentFiber K π r :=
  (f.restrictScalars K).restrict fun _ hx ↦ map_decentFiber_le f hf (Submodule.mem_map_of_mem hx)

@[simp]
theorem coe_decentFiberMap_apply (f : N →ₗ[L] N') (hf : ∀ x, f (Φ x) = Φ' (f x))
    (x : Φ.decentFiber K π r) : (decentFiberMap K π r f hf x : N') = f x :=
  (rfl)

/-- The decent fibre functor preserves identities. -/
@[simp]
theorem decentFiberMap_id :
    decentFiberMap K π r (LinearMap.id : N →ₗ[L] N) (fun _ ↦ rfl) (Φ' := Φ) = LinearMap.id :=
  (rfl)

/-- The decent fibre functor preserves composition. -/
theorem decentFiberMap_comp {N'' : Type*} [AddCommGroup N''] [Module L N''] [Module K N'']
    [IsScalarTower K L N''] {Φ'' : N'' →ₛₗ[σ] N''} (g : N' →ₗ[L] N'') (f : N →ₗ[L] N')
    (hg : ∀ x, g (Φ' x) = Φ'' (g x)) (hf : ∀ x, f (Φ x) = Φ' (f x)) :
    decentFiberMap K π r (g.comp f) (fun x ↦ by simp [hf, hg]) =
      (decentFiberMap K π r g hg).comp (decentFiberMap K π r f hf) :=
  (rfl)

/-- **Faithfulness of the decent fibre functor.** If `N` has a basis `e` with
`Φ ^ r (e i) = π ^ (a i) • e i`, two morphisms out of `N` inducing the same map of decent fibres
are equal. -/
theorem eq_of_decentFiberMap_eq {ι : Type*} {e : Basis ι L N} {a : ι → ℤ}
    (he : ∀ i, Φ^[r] (e i) = π ^ a i • e i) {f g : N →ₗ[L] N'} (hf : ∀ x, f (Φ x) = Φ' (f x))
    (hg : ∀ x, g (Φ x) = Φ' (g x)) (h : decentFiberMap K π r f hf = decentFiberMap K π r g hg) :
    f = g :=
  LinearMap.ext_on (span_decentFiber_eq_top K he) fun x hx ↦
    congrArg Subtype.val (LinearMap.congr_fun h ⟨x, hx⟩)

/-- If `σ` fixes `π` and sends the scalars coming from `K` to scalars coming from `K`, then `Φ`
maps the decent fibre into itself. For `N = V ⊗ L` with Frobenius `ρ(b) σ` and
`K = ℚ_{p^r}`, this is the stability of `V ⊗ ℚ_{p^r}` under `ρ(b) σ`. -/
theorem mapsTo_decentFiber (hσπ : σ π = π)
    (hσK : ∀ k : K, σ (algebraMap K L k) ∈ Set.range (algebraMap K L)) :
    Set.MapsTo Φ (Φ.decentFiber K π r) (Φ.decentFiber K π r) := by
  intro x hx
  induction hx using Submodule.span_induction with
  | mem y hy =>
    obtain ⟨c, hc⟩ := hy
    refine mem_decentFiber_of_iterate_eq (c := c) ?_
    rw [← Function.iterate_succ_apply, Function.iterate_succ_apply', hc, map_smulₛₗ, map_zpow₀,
      hσπ]
  | zero => simp
  | add y z _ _ hy hz => simpa using add_mem hy hz
  | smul k y _ hy =>
    obtain ⟨k', hk'⟩ := hσK k
    rw [← algebraMap_smul L k y, map_smulₛₗ, ← hk', algebraMap_smul]
    exact Submodule.smul_mem _ k' hy

/-- The scalar extension maps of decent fibres are natural in Frobenius-equivariant maps,
even at periods for which they are not isomorphisms. -/
theorem comp_liftBaseChange_decentFiber_subtype (f : N →ₗ[L] N')
    (hf : ∀ x, f (Φ x) = Φ' (f x)) :
    f.comp ((Φ.decentFiber K π r).subtype.liftBaseChange L) =
      ((Φ'.decentFiber K π r).subtype.liftBaseChange L).comp
        ((decentFiberMap K π r f hf).baseChange L) :=
  (liftBaseChange_comp_baseChange L (by ext; simp)).symm

/-- **Exactness of the decent fibre.** Over a faithfully flat coefficient extension,
if scalar extension recovers the three spaces, a pair of Frobenius-equivariant maps is
exact on the fibres if and only if it is exact on the original spaces. -/
theorem exact_decentFiberMap_iff {N'' : Type*} [AddCommGroup N''] [Module L N''] [Module K N'']
    [IsScalarTower K L N''] {Φ'' : N'' →ₛₗ[σ] N''} [Module.FaithfullyFlat K L]
    (hV : IsBaseChange L (Φ.decentFiber K π r).subtype)
    (hW : IsBaseChange L (Φ'.decentFiber K π r).subtype)
    (hU : IsBaseChange L (Φ''.decentFiber K π r).subtype)
    (f : N →ₗ[L] N') (g : N' →ₗ[L] N'')
    (hf : ∀ x, f (Φ x) = Φ' (f x)) (hg : ∀ x, g (Φ' x) = Φ'' (g x)) :
    Function.Exact (decentFiberMap K π r f hf) (decentFiberMap K π r g hg) ↔
      Function.Exact f g := by
  rw [← Module.FaithfullyFlat.lTensor_exact_iff_exact K L,
    ← baseChange_eq_lTensor, ← baseChange_eq_lTensor]
  exact exact_iff_of_surjective_of_bijective_of_injective _ _ f g _ _ _
    (comp_liftBaseChange_decentFiber_subtype f hf) (comp_liftBaseChange_decentFiber_subtype g hg)
    hV.liftBaseChange_bijective.surjective hW.liftBaseChange_bijective
    hU.liftBaseChange_bijective.injective

section DecentBasis

/-! ### The decent fibre of a decent basis -/

variable {ι : Type*} {e : Basis ι L N} {a : ι → ℤ} {Γ₀ : Type*}
  [LinearOrderedCommGroupWithZero Γ₀] {v : Valuation L Γ₀}

/-- If `σ` preserves a valuation `v` with `v π ≠ 1` and every element of `L` fixed by `σ ^ r`
comes from `K`, then the decent fibre of `Φ` is the `K`-span of any basis `e` with
`Φ ^ r (e i) = π ^ (a i) • e i`. -/
theorem decentFiber_eq_span_range (hv : ∀ x, v (σ x) = v x) (hπ : π ≠ 0) (hvπ : v π ≠ 1)
    (hK : ∀ x, σ^[r] x = x → x ∈ Set.range (algebraMap K L))
    (he : ∀ i, Φ^[r] (e i) = π ^ a i • e i) :
    Φ.decentFiber K π r = Submodule.span K (Set.range e) := by
  refine le_antisymm (decentFiber_le_iff.2 fun x c hx ↦ ?_)
    (Submodule.span_le.2 (Set.range_subset_iff.2 fun i ↦ mem_decentFiber_of_iterate_eq (he i)))
  -- Each coordinate of `x` is either zero, at a basis vector of the wrong exponent, or fixed by
  -- `σ ^ r`, hence a scalar from `K`.
  refine (e.mem_span_range_iff_forall_repr_mem x).2 fun i ↦ ?_
  by_cases hi : a i = c
  · refine hK _ (mul_left_cancel₀ (zpow_ne_zero c hπ) ?_).symm
    have h := repr_iterate x (fun i _ ↦ he i) i
    rwa [hx, map_smul, smul_apply, smul_eq_mul, hi, mul_comm (σ^[r] _)] at h
  · exact ⟨0, by rw [map_zero, repr_eq_zero_of_iterate_eq hv hπ hvπ he hx hi]⟩

/-- **Scalar extension of the decent fibre.** If `N` has a basis `e` with
`Φ ^ r (e i) = π ^ (a i) • e i`, `σ` preserves a valuation `v` with `v π ≠ 1` and every element of
`L` fixed by `σ ^ r` comes from `K`, then the inclusion of the decent fibre into `N` is a base
change from `K` to `L`: the natural map `L ⊗[K] Φ.decentFiber K π r → N` is an isomorphism. -/
theorem isBaseChange_decentFiber_subtype (hv : ∀ x, v (σ x) = v x) (hπ : π ≠ 0)
    (hvπ : v π ≠ 1) (hK : ∀ x, σ^[r] x = x → x ∈ Set.range (algebraMap K L))
    (he : ∀ i, Φ^[r] (e i) = π ^ a i • e i) :
    IsBaseChange L (Φ.decentFiber K π r).subtype := by
  rw [decentFiber_eq_span_range hv hπ hvπ hK he]
  exact e.isBaseChange_span

variable [FaithfulSMul K L]

/-- For a basis `e` of `N` with `Φ ^ r (e i) = π ^ (a i) • e i`, the `K`-basis of the decent fibre
with the same vectors, when `σ` preserves a valuation `v` with `v π ≠ 1` and every element of `L`
fixed by `σ ^ r` comes from `K`. -/
noncomputable def decentFiberBasis (hv : ∀ x, v (σ x) = v x) (hπ : π ≠ 0) (hvπ : v π ≠ 1)
    (hK : ∀ x, σ^[r] x = x → x ∈ Set.range (algebraMap K L))
    (he : ∀ i, Φ^[r] (e i) = π ^ a i • e i) : Basis ι K (Φ.decentFiber K π r) :=
  (Basis.span (e.linearIndependent.restrict_scalars' K)).map
    (LinearEquiv.ofEq _ _ (decentFiber_eq_span_range hv hπ hvπ hK he).symm)

@[simp]
theorem coe_decentFiberBasis (hv : ∀ x, v (σ x) = v x) (hπ : π ≠ 0) (hvπ : v π ≠ 1)
    (hK : ∀ x, σ^[r] x = x → x ∈ Set.range (algebraMap K L))
    (he : ∀ i, Φ^[r] (e i) = π ^ a i • e i) (i : ι) :
    (decentFiberBasis hv hπ hvπ hK he i : N) = e i := by
  simp [decentFiberBasis]

/-- If `N` has a basis `e` with `Φ ^ r (e i) = π ^ (a i) • e i`, `σ` preserves a valuation `v`
with `v π ≠ 1` and every element of `L` fixed by `σ ^ r` comes from `K`, then the `K`-dimension
of the decent fibre is the `L`-dimension of `N`. -/
theorem finrank_decentFiber (hv : ∀ x, v (σ x) = v x) (hπ : π ≠ 0) (hvπ : v π ≠ 1)
    (hK : ∀ x, σ^[r] x = x → x ∈ Set.range (algebraMap K L))
    (he : ∀ i, Φ^[r] (e i) = π ^ a i • e i) :
    finrank K (Φ.decentFiber K π r) = finrank L N := by
  have := (algebraMap K L).domain_nontrivial
  rw [finrank_eq_nat_card_basis (decentFiberBasis hv hπ hvπ hK he), finrank_eq_nat_card_basis e]

end DecentBasis

end LinearMap

namespace TauCeti

variable {L : Type*} [Field L] {σ : L ≃+* L} {π : L} (K : Type*) [CommRing K] [Algebra K L]
  [FaithfulSMul K L] {Γ₀ : Type*} [LinearOrderedCommGroupWithZero Γ₀] {v : Valuation L Γ₀}

/-- If `σ` fixes `π` and preserves a valuation `v` with `v π ≠ 1`, and every element of `L` fixed
by `σ ^ n` comes from `K`, then for every multiple `n` of `r` the decent fibre of period `n` of the
standard block `D(s, r)` has `K`-dimension `r`. For instance the block `D(1, 2)` of slope `1 / 2`
has a decent fibre of dimension `2` over `ℚ_{p^2}` at period `2`. -/
theorem finrank_decentFiber_standardBlockFrobenius (hσπ : σ π = π) (hv : ∀ x, v (σ x) = v x)
    (hπ : π ≠ 0) (hvπ : v π ≠ 1) {n : ℕ} (hK : ∀ x, σ^[n] x = x → x ∈ Set.range (algebraMap K L))
    (s : ℤ) {r : ℕ} (hrn : r ∣ n) :
    finrank K ((standardBlockFrobenius σ π s r).decentFiber K π n) = r := by
  rw [LinearMap.finrank_decentFiber (e := Pi.basisFun L (Fin r)) (a := fun _ ↦ s * (n / r : ℕ))
    hv hπ hvπ hK fun i ↦ by
      rw [Pi.basisFun_apply, standardBlockFrobenius_iterate_single_of_dvd hσπ hrn],
    finrank_fin_fun]

end TauCeti
