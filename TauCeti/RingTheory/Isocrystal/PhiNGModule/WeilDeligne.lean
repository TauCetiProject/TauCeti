/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RepresentationTheory.WeilDeligne.Basic
public import TauCeti.RingTheory.Isocrystal.PhiNGModule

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

/-! ### Powers of the Frobenius -/

/-- The Frobenius as an automorphism of the additive group `D`. -/
noncomputable def frobeniusAddAut (M : PhiNGModule σ c G D) : AddAut D :=
  AddEquiv.ofBijective M.frobenius M.frobenius_bijective

@[simp]
theorem frobeniusAddAut_apply (M : PhiNGModule σ c G D) (x : D) :
    M.frobeniusAddAut x = M.frobenius x :=
  (rfl)

section Action

variable (M : PhiNGModule σ c G D)

/-- The power `φ ^ n` is semilinear for `σ ^ n`. -/
theorem frobeniusAddAut_zpow_smul (n : ℤ) (a : L) (x : D) :
    (n • M.frobeniusAddAut) (a • x) = (σ ^ n) a • (n • M.frobeniusAddAut) x := by
  have h (a : L) (x : D) : (-M.frobeniusAddAut) (a • x) = σ⁻¹ a • (-M.frobeniusAddAut) x := by
    refine M.frobeniusAddAut.injective ?_
    rw [AddAut.apply_neg_self, frobeniusAddAut_apply, map_smulₛₗ, ← frobeniusAddAut_apply,
      AddAut.apply_neg_self]
    exact congrArg (· • x) (AlgEquiv.apply_symm_apply σ a).symm
  induction n generalizing a x with
  | zero => simp
  | succ n ih =>
    rw [add_one_zsmul, zpow_add_one, AddAut.add_apply, AddAut.add_apply, AlgEquiv.mul_apply,
      frobeniusAddAut_apply, map_smulₛₗ]
    exact ih _ _
  | pred n ih =>
    rw [sub_one_zsmul, zpow_sub_one, AddAut.add_apply, AddAut.add_apply, AlgEquiv.mul_apply, h, ih]

/-- The powers of the Frobenius commute with the action of `G`. -/
theorem smul_frobeniusAddAut_zpow (g : G) (n : ℤ) (x : D) :
    g • (n • M.frobeniusAddAut) x = (n • M.frobeniusAddAut) (g • x) := by
  have h : AddCommute (DistribMulAction.toAddEquiv D g : AddAut D) M.frobeniusAddAut :=
    AddEquiv.ext fun x ↦ M.smul_frobenius g x
  exact DFunLike.congr_fun (h.zsmul_right n).eq x

/-- The powers of `σ` fix the elements that `σ` fixes. -/
private theorem zpow_apply_eq_self {b : L} (hb : σ b = b) (n : ℤ) : (σ ^ n) b = b :=
  (Subgroup.zpowers_le (H := MulAction.stabilizer (L ≃ₐ[F] L) b)).2
    (MulAction.mem_stabilizer_iff.2 hb) ⟨n, rfl⟩

/-- If `σ` fixes `c`, then `N φ ^ n = c ^ n φ ^ n N`. -/
theorem monodromy_frobeniusAddAut_zpow (hc : σ c = c) (hc0 : c ≠ 0) (n : ℤ) (x : D) :
    M.monodromy ((n • M.frobeniusAddAut) x) =
      c ^ n • (n • M.frobeniusAddAut) (M.monodromy x) := by
  have h (x : D) : M.monodromy ((-M.frobeniusAddAut) x) =
      c⁻¹ • (-M.frobeniusAddAut) (M.monodromy x) := by
    refine M.frobeniusAddAut.injective ?_
    have h1 := M.monodromy_frobenius ((-M.frobeniusAddAut) x)
    rw [← frobeniusAddAut_apply, AddAut.apply_neg_self] at h1
    rw [frobeniusAddAut_apply, frobeniusAddAut_apply, map_smulₛₗ, ← frobeniusAddAut_apply M
      ((-M.frobeniusAddAut) _), AddAut.apply_neg_self, h1]
    simp [hc, hc0]
  induction n generalizing x with
  | zero => simp
  | succ n ih =>
    rw [add_one_zsmul, AddAut.add_apply, AddAut.add_apply, ih, frobeniusAddAut_apply,
      M.monodromy_frobenius, frobeniusAddAut_zpow_smul, frobeniusAddAut_apply, smul_smul,
      zpow_add_one₀ hc0]
    congr 2
    exact zpow_apply_eq_self hc _
  | pred n ih =>
    rw [sub_one_zsmul, AddAut.add_apply, AddAut.add_apply, ih, h, frobeniusAddAut_zpow_smul,
      smul_smul, zpow_sub_one₀ hc0]
    congr 2
    exact zpow_apply_eq_self (by rw [map_inv₀, hc]) _

/-- A morphism of `(φ, N, G)`-modules commutes with the powers of the Frobenii. -/
theorem map_frobeniusAddAut_zpow [SMulCommClass G F L] [Module F D'] [IsScalarTower F L D']
    {M : PhiNGModule σ c G D} {M' : PhiNGModule σ c G D'} {f : D →ₗ[L] D'}
    (hf : f ∈ M.homSubmodule M') (n : ℤ) (x : D) :
    f ((n • M.frobeniusAddAut) x) = (n • M'.frobeniusAddAut) (f x) := by
  replace hf := (mem_homSubmodule_iff.1 hf).1
  have h (x : D) : f ((-M.frobeniusAddAut) x) = (-M'.frobeniusAddAut) (f x) := by
    refine M'.frobeniusAddAut.injective ?_
    rw [AddAut.apply_neg_self, frobeniusAddAut_apply, ← hf, ← frobeniusAddAut_apply,
      AddAut.apply_neg_self]
  induction n generalizing x with
  | zero => simp
  | succ n ih =>
    rw [add_one_zsmul, add_one_zsmul, AddAut.add_apply, AddAut.add_apply, ih, frobeniusAddAut_apply,
      frobeniusAddAut_apply, hf]
  | pred n ih => rw [sub_one_zsmul, sub_one_zsmul, AddAut.add_apply, AddAut.add_apply, ih, h]

/-! ### The linear action -/

variable (a : G →* Multiplicative ℤ) (ha : ∀ (g : G) (x : L), g • x = (σ ^ (a g).toAdd) x)

/-- **The linear action of a `(φ, N, G)`-module.** If `g` acts on `L` as `σ ^ a(g)`, then
`r(g) = g ∘ φ ^ (-a(g))` is a representation of `G` on `D` over `L`. -/
noncomputable def weilAction : Representation L G D where
  toFun g :=
    { toFun x := g • ((-(a g).toAdd) • M.frobeniusAddAut) x
      map_add' x y := by rw [map_add, smul_add]
      map_smul' b x := by
        rw [frobeniusAddAut_zpow_smul, smul_distrib_smul, ha, ← AlgEquiv.mul_apply, ← zpow_add,
          add_neg_cancel, zpow_zero, AlgEquiv.one_apply, RingHom.id_apply] }
  map_one' := LinearMap.ext fun x ↦ by simp
  map_mul' g h := LinearMap.ext fun x ↦ by
    simp only [LinearMap.coe_mk, AddHom.coe_mk, mul_apply_eq_comp]
    rw [← smul_frobeniusAddAut_zpow, mul_smul, map_mul, toAdd_mul, neg_add, add_zsmul,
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
theorem weilAction_monodromy (hq : (q : L) ≠ 0) (g : G) (x : D) :
    M.weilAction a ha g (M.monodromy x) =
      (q : L) ^ (a g).toAdd • M.monodromy (M.weilAction a ha g x) := by
  have h : g • (q : L) ^ (-(a g).toAdd) = (q : L) ^ (-(a g).toAdd) := by
    rw [ha, map_zpow₀, map_natCast]
  have hσ : σ (q : L) = q := map_natCast σ q
  rw [weilAction_apply, weilAction_apply, ← M.smul_monodromy,
    M.monodromy_frobeniusAddAut_zpow hσ hq, smul_distrib_smul g _ (_ : D), h,
    smul_smul, ← zpow_add₀ hq, add_neg_cancel, zpow_zero, one_smul]

variable [TopologicalSpace G]

/-- **The Weil–Deligne parameter of a `(φ, N, G)`-module** with `N φ = q φ N`, for a group `G` that
acts on `L` through `σ ^ a(g)`: the action `r(g) = g ∘ φ ^ (-a(g))` with the monodromy `N`. -/
noncomputable def weilDeligne (hq : (q : L) ≠ 0) (hN : IsNilpotent M.monodromy)
    (hr : IsOpen ((M.weilAction a ha).ker : Set G)) : WeilDeligneParameter L G D a q where
  r := M.weilAction a ha
  isOpen_ker := hr
  N := M.monodromy
  isNilpotent_N := hN
  conj_N g := LinearMap.ext fun x ↦ by
    rw [mul_apply_eq_comp, mul_apply_eq_comp, weilAction_monodromy M a ha hq,
      Representation.self_inv_apply, LinearMap.smul_apply]

@[simp]
theorem weilDeligne_r (hq : (q : L) ≠ 0) (hN : IsNilpotent M.monodromy)
    (hr : IsOpen ((M.weilAction a ha).ker : Set G)) :
    (M.weilDeligne a ha hq hN hr).r = M.weilAction a ha :=
  (rfl)

@[simp]
theorem weilDeligne_N (hq : (q : L) ≠ 0) (hN : IsNilpotent M.monodromy)
    (hr : IsOpen ((M.weilAction a ha).ker : Set G)) :
    (M.weilDeligne a ha hq hN hr).N = M.monodromy :=
  (rfl)

/-- A morphism of `(φ, N, G)`-modules is a morphism of the Weil–Deligne parameters. -/
noncomputable def weilDeligneMap [SMulCommClass G F L] [Module F D'] [IsScalarTower F L D']
    {M : PhiNGModule σ (q : L) G D} {M' : PhiNGModule σ (q : L) G D'} (hq : (q : L) ≠ 0)
    {hN : IsNilpotent M.monodromy} {hr : IsOpen ((M.weilAction a ha).ker : Set G)}
    {hN' : IsNilpotent M'.monodromy} {hr' : IsOpen ((M'.weilAction a ha).ker : Set G)}
    (f : M.homSubmodule M') :
    (M.weilDeligne a ha hq hN hr).Hom (M'.weilDeligne a ha hq hN' hr') where
  toLinearMap := f
  isIntertwining' g := LinearMap.ext fun x ↦ by
    rw [LinearMap.comp_apply, LinearMap.comp_apply, weilDeligne_r, weilDeligne_r,
      weilAction_apply, weilAction_apply,
      (mem_homSubmodule_iff.1 f.property).2.2, map_frobeniusAddAut_zpow f.property]
  comp_N := by
    rw [weilDeligne_N, weilDeligne_N]
    exact LinearMap.ext (mem_homSubmodule_iff.1 f.property).2.1

/-- The morphism of parameters is the same linear map. -/
@[simp]
theorem weilDeligneMap_toLinearMap [SMulCommClass G F L] [Module F D'] [IsScalarTower F L D']
    {M : PhiNGModule σ (q : L) G D} {M' : PhiNGModule σ (q : L) G D'} (hq : (q : L) ≠ 0)
    {hN : IsNilpotent M.monodromy} {hr : IsOpen ((M.weilAction a ha).ker : Set G)}
    {hN' : IsNilpotent M'.monodromy} {hr' : IsOpen ((M'.weilAction a ha).ker : Set G)}
    (f : M.homSubmodule M') :
    (weilDeligneMap a ha hq (hN := hN) (hr := hr) (hN' := hN') (hr' := hr') f).toLinearMap = f :=
  (rfl)

end Parameter

end TauCeti.PhiNGModule
