/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RepresentationTheory.WeilDeligne.Basic
public import TauCeti.RingTheory.Isocrystal.PhiNGModule.Frobenius

/-!
# The Weil–Deligne parameter of a `(φ, N, G)`-module

Let `D` be a `(φ, N, G)`-module over a field `L` with automorphism `σ`, for a group `G` that acts on
`L` through powers of `σ`: there is a homomorphism `a : G → ℤ` with `g • x = σ ^ a(g) x` for `x` in
`L`. The action of `g` on `D` is semilinear for `σ ^ a(g)`, and so is `φ ^ a(g)`. Hence

`r(g) = g ∘ φ ^ (-a(g))`

is `L`-linear. Since `φ` commutes with `G`, this is a representation of `G` on `D`. The relation
`N φ = c φ N` gives `r(g) N r(g)⁻¹ = c ^ a(g) N` if `σ` fixes `c`. If `c = q` is a natural number,
`N` is nilpotent and the kernel of `r` is open, then `(D, r, N)` is a Weil–Deligne parameter.

The case of interest is Fontaine's construction for a potentially semistable representation of the
Galois group of a finite extension `F'` of `ℚ_p`. There `L` is the maximal unramified subfield of a
finite Galois extension `F` of `F'`, `G` is the Weil group of `F'`, which acts on `D` through the
Galois group of `F` over `F'`, `q = p`, and `a(g)` is the degree of the residue field of `F'` times
the exponent of the arithmetic Frobenius in `g`.

## Main definitions

* `TauCeti.PhiNGModule.weilAction`: the representation `r(g) = g ∘ φ ^ (-a(g))` on `D`.
* `TauCeti.PhiNGModule.weilDeligne`: the Weil–Deligne parameter `(D, r, N)`.
* `TauCeti.PhiNGModule.weilDeligneMap`: the morphism of parameters given by a morphism of
  `(φ, N, G)`-modules. In particular, coefficients that act on `D` by endomorphisms also act on the
  parameter.

## References

* D. Savitt, *On a conjecture of Conrad, Diamond, and Taylor*, Duke Math. J. 128 (2005), §2.2.
* J.-M. Fontaine, *Représentations l-adiques potentiellement semi-stables*, Astérisque 223 (1994),
  §2.3.
-/

public section

open Multiplicative

namespace TauCeti.PhiNGModule

variable {F L : Type*} [CommRing F] [Field L] [Algebra F L] {σ : L ≃ₐ[F] L} {c : L}
  {G : Type*} [Group G] [MulSemiringAction G L]
  {D : Type*} [AddCommGroup D] [Module L D] [DistribMulAction G D] [SMulDistribClass G L D]
  {D' : Type*} [AddCommGroup D'] [Module L D'] [DistribMulAction G D'] [SMulDistribClass G L D']

/-! ### The linear action -/

section Action

variable (M : PhiNGModule σ c G D)

variable (a : G →* Multiplicative ℤ) (ha : ∀ (g : G) (x : L), g • x = (σ ^ (a g).toAdd) x)

/-- **The linear action of a `(φ, N, G)`-module.** If `g` acts on `L` as `σ ^ a(g)`, then
`r(g) = g ∘ φ ^ (-a(g))` is a representation of `G` on `D` over `L`. -/
noncomputable def weilAction : Representation L G D where
  toFun g :=
    { toFun x := g • ((-(a g).toAdd) • M.frobeniusAddAut) x
      map_add' x y := by rw [map_add, smul_add]
      map_smul' b x := by
        rw [zsmul_frobeniusAddAut_apply_smul, smul_distrib_smul, ha, ← AlgEquiv.mul_apply,
          ← zpow_add, add_neg_cancel, zpow_zero, AlgEquiv.one_apply, RingHom.id_apply] }
  map_one' := LinearMap.ext fun x ↦ by simp
  map_mul' g h := LinearMap.ext fun x ↦ by
    simp only [LinearMap.coe_mk, AddHom.coe_mk, mul_apply_eq_comp]
    rw [← smul_zsmul_frobeniusAddAut_apply, mul_smul, map_mul, toAdd_mul, neg_add, add_zsmul,
      AddAut.add_apply]

/-- The formula `r(g) x = g • φ ^ (-a(g)) x`. -/
theorem weilAction_apply (g : G) (x : D) :
    M.weilAction a ha g x = g • ((-(a g).toAdd) • M.frobeniusAddAut) x :=
  (rfl)

end Action

/-! ### The Weil–Deligne parameter -/

section Parameter

variable {q : ℕ} (M : PhiNGModule σ (q : L) G D) (a : G →* Multiplicative ℤ)
  (ha : ∀ (g : G) (x : L), g • x = (σ ^ (a g).toAdd) x)

/-- The relation `r(g) N = q ^ a(g) N r(g)` between the linear action and the monodromy. -/
theorem weilAction_monodromy (g : G) (x : D) :
    M.weilAction a ha g (M.monodromy x) =
      (q : L) ^ (a g).toAdd • M.monodromy (M.weilAction a ha g x) := by
  by_cases hq : (q : L) = 0
  · simp [M.monodromy_eq_zero_of_eq_zero hq]
  have h : g • (q : L) ^ (-(a g).toAdd) = (q : L) ^ (-(a g).toAdd) := by
    rw [ha, map_zpow₀, map_natCast]
  have hσ : σ (q : L) = q := map_natCast σ q
  rw [weilAction_apply, weilAction_apply, ← M.smul_monodromy,
    M.monodromy_zsmul_frobeniusAddAut_apply hσ, smul_distrib_smul g _ (_ : D), h,
    smul_smul, ← zpow_add₀ hq, add_neg_cancel, zpow_zero, one_smul]

variable [TopologicalSpace G]

/-- **The Weil–Deligne parameter of a `(φ, N, G)`-module** with `N φ = q φ N`, for a group `G` that
acts on `L` through `σ ^ a(g)`: the action `r(g) = g ∘ φ ^ (-a(g))` with the monodromy `N`. -/
noncomputable def weilDeligne (hN : IsNilpotent M.monodromy)
    (hr : IsOpen ((M.weilAction a ha).ker : Set G)) : WeilDeligneParameter L G D a q where
  r := M.weilAction a ha
  isOpen_ker := hr
  N := M.monodromy
  isNilpotent_N := hN
  conj_N g := LinearMap.ext fun x ↦ by
    rw [mul_apply_eq_comp, mul_apply_eq_comp, weilAction_monodromy M a ha,
      Representation.self_inv_apply, LinearMap.smul_apply]

@[simp]
theorem weilDeligne_r (hN : IsNilpotent M.monodromy)
    (hr : IsOpen ((M.weilAction a ha).ker : Set G)) :
    (M.weilDeligne a ha hN hr).r = M.weilAction a ha :=
  (rfl)

@[simp]
theorem weilDeligne_N (hN : IsNilpotent M.monodromy)
    (hr : IsOpen ((M.weilAction a ha).ker : Set G)) :
    (M.weilDeligne a ha hN hr).N = M.monodromy :=
  (rfl)

variable [SMulCommClass G F L] [Module F D'] [IsScalarTower F L D'] {M' : PhiNGModule σ (q : L) G
    D'}
  {hN : IsNilpotent M.monodromy} {hr : IsOpen ((M.weilAction a ha).ker : Set G)}
  {hN' : IsNilpotent M'.monodromy} {hr' : IsOpen ((M'.weilAction a ha).ker : Set G)}

variable {M}

/-- A morphism of `(φ, N, G)`-modules is a morphism of the Weil–Deligne parameters. -/
noncomputable def weilDeligneMap (f : M.homSubmodule M') :
    (M.weilDeligne a ha hN hr).Hom (M'.weilDeligne a ha hN' hr') where
  toLinearMap := f
  isIntertwining' g := LinearMap.ext fun x ↦ by
    rw [LinearMap.comp_apply, LinearMap.comp_apply, weilDeligne_r, weilDeligne_r,
      weilAction_apply, weilAction_apply,
      (mem_homSubmodule_iff.1 f.property).2.2,
      map_zsmul_frobeniusAddAut_apply (mem_homSubmodule_iff.1 f.property).1]
  comp_N := by
    rw [weilDeligne_N, weilDeligne_N]
    exact LinearMap.ext (mem_homSubmodule_iff.1 f.property).2.1

/-- The morphism of parameters is the same linear map. -/
@[simp]
theorem weilDeligneMap_toLinearMap (f : M.homSubmodule M') :
    (weilDeligneMap a ha (hN := hN) (hr := hr) (hN' := hN') (hr' := hr') f).toLinearMap = f :=
  (rfl)

/-- The morphism of parameters takes the same values. -/
@[simp]
theorem weilDeligneMap_apply (f : M.homSubmodule M') (x : D) :
    weilDeligneMap a ha (hN := hN) (hr := hr) (hN' := hN') (hr' := hr') f x =
      (f : D →ₗ[L] D') x :=
  (rfl)

/-- The identity gives the identity morphism of the parameter. -/
@[simp]
theorem weilDeligneMap_id [Module F D] [IsScalarTower F L D] :
    weilDeligneMap a ha (hN := hN) (hr := hr) (hN' := hN) (hr' := hr)
        ⟨LinearMap.id, id_mem_homSubmodule M⟩ =
      WeilDeligneParameter.Hom.id (M.weilDeligne a ha hN hr) := by
  ext x
  simp

/-- The morphisms of parameters respect composition. -/
theorem weilDeligneMap_comp {D'' : Type*} [AddCommGroup D''] [Module L D''] [DistribMulAction G D'']
    [SMulDistribClass G L D''] [Module F D''] [IsScalarTower F L D'']
    {M'' : PhiNGModule σ (q : L) G D''} {hN'' : IsNilpotent M''.monodromy}
    {hr'' : IsOpen ((M''.weilAction a ha).ker : Set G)} (f : M.homSubmodule M')
    (f' : M'.homSubmodule M'') :
    weilDeligneMap a ha (hN := hN) (hr := hr) (hN' := hN'') (hr' := hr'')
        ⟨_, comp_mem_homSubmodule f.property f'.property⟩ =
      (weilDeligneMap a ha (hN := hN') (hr := hr') (hN' := hN'') (hr' := hr'') f').comp
        (weilDeligneMap a ha f) := by
  ext x
  simp

/-- The morphisms of parameters respect addition. -/
theorem weilDeligneMap_add (f f' : M.homSubmodule M') :
    weilDeligneMap a ha (hN := hN) (hr := hr) (hN' := hN') (hr' := hr') (f + f') =
      weilDeligneMap a ha f + weilDeligneMap a ha f' :=
  WeilDeligneParameter.Hom.ext (rfl)

end Parameter

end TauCeti.PhiNGModule
