/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Category.ModuleCat.Basic
public import Mathlib.Algebra.Module.Torsion.Basic
public import Mathlib.CategoryTheory.ObjectProperty.ClosedUnderIsomorphisms
public import Mathlib.LinearAlgebra.LinearDisjoint
public import Mathlib.LinearAlgebra.TensorProduct.Submodule
public import Mathlib.RingTheory.Flat.Basic
public import Mathlib.RingTheory.Localization.Away.Basic
public import TauCeti.LinearAlgebra.Isomorphisms
public import TauCeti.RingTheory.Ideal.TensorProduct
import Mathlib.RingTheory.Flat.Equalizer
import TauCeti.LinearAlgebra.Pi.Map
import TauCeti.LinearAlgebra.TensorProduct.Basic

/-!
# Basic setups for almost mathematics

Almost mathematics in the sense of Gabber–Ramero is developed relative to a *basic setup*
`(V, m)`: a commutative ring `V` with an ideal `m` such that `m * m = m` and such that
`m~ := m ⊗[V] m` is a flat `V`-module. A `V`-module is *almost zero* if it is killed by `m`, and a
linear map is an *almost isomorphism* if its kernel and cokernel are almost zero. Idempotence of
`m` is what makes almost zero modules stable under extensions, and flatness of `m~` is what makes
the left adjoint `M ↦ M_! = m~ ⊗[V] M` of the functor of almost elements exact. A basic setup is
data rather than a type class, because one ring carries several setups: for a perfectoid Tate
ring `R` one uses both `(R°, R°°)` and the ideal of compatible `p`-power roots of a
pseudouniformiser.

## Main definitions

* `TauCeti.Almost.BasicSetup`: a basic setup `(V, m)`.
* `TauCeti.Almost.BasicSetup.tilde`: the flat `V`-module `m~ = m ⊗[V] m`, with the multiplication
  maps `tildeMul : m~ → V` and `tildeToIdeal : m~ → m`.
* `TauCeti.Almost.BasicSetup.tildeTensorIdealEquiv`: the linear equivalence `m~ ⊗[V] m ≃ m~`,
  `t ⊗ z ↦ z • t`, which makes `m~` an idempotent module.
* `TauCeti.Almost.BasicSetup.IsAlmostZero`: a module killed by `m`, and the corresponding object
  property `TauCeti.Almost.BasicSetup.almostZero` of `ModuleCat V`.
* `TauCeti.Almost.BasicSetup.IsAlmostIso`: a linear map with almost zero kernel and cokernel.
* `TauCeti.Almost.BasicSetup.classical`, `TauCeti.Almost.BasicSetup.zero`: the setups `(V, V)`,
  which recovers ordinary commutative algebra, and `(V, 0)`, for which every module is almost
  zero.
* `TauCeti.Almost.BasicSetup.baseChange`: the setup `(W, mW)` for a `V`-algebra `W`.
* `TauCeti.Almost.BasicSetup.IsFilteredPrincipal`, `TauCeti.Almost.BasicSetup.PowersGenerate`:
  Gabber–Ramero's conditions (A) (`m` is a directed union of principal ideals) and (B) (for every
  `k ≥ 1` the `k`-th powers of elements of `m` generate `m`).

## Main results

* `TauCeti.Almost.BasicSetup.tmul_comm`: `x ⊗ y = y ⊗ x` in `m~` (Gabber–Ramero, Claim 2.1.10).
* `TauCeti.Almost.BasicSetup.isAlmostZero_iff_subsingleton_ideal_tensor` and
  `TauCeti.Almost.BasicSetup.isAlmostZero_iff_subsingleton_tilde_tensor`: `M` is almost zero iff
  `m ⊗[V] M = 0` iff `m~ ⊗[V] M = 0`.
* `TauCeti.Almost.BasicSetup.IsAlmostZero.of_injective`,
  `TauCeti.Almost.BasicSetup.IsAlmostZero.of_surjective` and `LinearEquiv.isAlmostZero_iff`:
  submodules, quotients and isomorphic copies of almost zero modules are almost zero.
* `TauCeti.Almost.BasicSetup.IsAlmostZero.tensorProduct`,
  `TauCeti.Almost.BasicSetup.IsAlmostZero.linearMap_of_domain` and
  `TauCeti.Almost.BasicSetup.IsAlmostZero.linearMap_of_codomain`: almost zero modules form a
  tensor ideal, stable under `P ⊗[V] -` and under `Hom` into and out of any module.
* `TauCeti.Almost.BasicSetup.isAlmostZero_classical_iff` and
  `TauCeti.Almost.BasicSetup.isAlmostIso_classical_iff`: in the classical setup, almost zero means
  zero and an almost isomorphism is a bijective linear map.
* `TauCeti.Almost.BasicSetup.tildeToIdeal_bijective_of_flat`: if `m` is flat, the multiplication
  map `m~ → m` is bijective.
* `TauCeti.Almost.BasicSetup.isAlmostIso_piMap`: a dependent product of linear almost
  isomorphisms is an almost isomorphism.
* `TauCeti.Almost.BasicSetup.isAlmostIso_subtype`: the inclusion `m → V` is an almost
  isomorphism.
* `TauCeti.Almost.BasicSetup.isAlmostZero_ker_iff_injective_lTensor_tilde`: the maps with almost
  zero kernel are exactly those that become injective after tensoring with `m~`.
* `TauCeti.Almost.BasicSetup.isAlmostIso_iff_lTensor_bijective`: almost isomorphisms are exactly
  the maps that become bijective after tensoring with `m~`.
* `TauCeti.Almost.BasicSetup.IsAlmostIso.lTensor` and
  `TauCeti.Almost.BasicSetup.IsAlmostIso.rTensor`: almost isomorphisms are stable under tensoring
  with any module.
* `TauCeti.Almost.BasicSetup.IsAlmostIso.exists_comp_eq_smul_id`: an almost isomorphism `f` has,
  for every `δ ∈ m`, a linear map `g` back with `f ∘ g = δ • id` and `g ∘ f = δ • id`.
* `TauCeti.Almost.BasicSetup.flat_tilde_map`: `mW ⊗[W] mW ≅ W ⊗[V] m~` is flat, so basic setups
  base change (the isomorphism is `Ideal.baseChangeTensorSelfEquiv`, valid for every idempotent
  ideal); `TauCeti.Almost.BasicSetup.eq_classical_of_isUnit_mem` and
  `TauCeti.Almost.BasicSetup.baseChange_away_eq_classical`: a setup whose ideal contains a unit, in
  particular after inverting an element of `m`, is the classical setup.
* `TauCeti.Almost.BasicSetup.isAlmostZero_baseChange_iff`: a `W`-module is almost zero for
  `(W, mW)` iff it is killed by the image of `m`.
* `TauCeti.Almost.BasicSetup.isAlmostIso_baseChange_iff`: a map of `W`-modules is an almost
  isomorphism for `(W, mW)` iff it is one of `V`-modules for `(V, m)`.
* `TauCeti.Almost.BasicSetup.IsAlmostZero.subsingleton_tensorProduct` and
  `TauCeti.Almost.BasicSetup.IsAlmostIso.bijective_lTensor`: base-changing along an algebra `W`
  with `mW = W` kills almost zero modules and turns almost isomorphisms into bijections.
* `TauCeti.Almost.BasicSetup.IsFilteredPrincipal.powersGenerate`: condition (A) implies
  condition (B); `TauCeti.Almost.BasicSetup.IsFilteredPrincipal.exists_le_span_singleton`: under
  condition (A), every finitely generated ideal inside `m` lies in a principal ideal `(z)` with
  `z ∈ m`.
* `TauCeti.Almost.BasicSetup.IsFilteredPrincipal.forall_fg_iff_forall_span_singleton`: under
  condition (A), antitone properties of finitely generated subideals can be tested on principal
  ideals generated by elements of `m`.
* `Submodule.mulMap_top_top_bijective`: the multiplication map `R ⊗[R] R → R` is bijective; it
  makes `(V, V)` a basic setup.

## References

* O. Gabber, L. Ramero, *Almost ring theory*, Lecture Notes in Mathematics 1800, §2.1:
  (2.1.1), Example 2.1.2, (2.1.3), Remark 2.1.4(i), (ii), (2.1.6) and Claim 2.1.10; §2.2, (2.2.5).
* P. Scholze, *Perfectoid spaces*, Publ. Math. IHÉS 116 (2012), §4.
* B. Bhatt, *Lecture notes for a class on perfectoid spaces*, §4.1.
-/

public section

open TensorProduct
open scoped Pointwise

/-- The multiplication map `R ⊗[R] R → R` of the top submodule of `R` is the identification
`R ⊗[R] R ≃ R`, hence bijective. -/
theorem Submodule.mulMap_top_top_bijective {R : Type*} [CommSemiring R] :
    Function.Bijective (Submodule.mulMap (⊤ : Submodule R R) (⊤ : Submodule R R)) := by
  have : Submodule.mulMap (⊤ : Submodule R R) (⊤ : Submodule R R) =
      ((TensorProduct.congr Submodule.topEquiv Submodule.topEquiv).trans
        (TensorProduct.lid R R)).toLinearMap :=
    TensorProduct.ext' fun x y ↦ by simp
  rw [this]
  exact LinearEquiv.bijective _

namespace TauCeti.Almost

universe u v

/-- A *basic setup* `(V, m)` for almost mathematics: an ideal `m` of the commutative ring `V`
with `m * m = m` such that `m~ = m ⊗[V] m` is a flat `V`-module (Gabber–Ramero (2.1.1) and the
standing assumption of (2.5.14)). It is data, not a class: one ring carries several setups. -/
@[ext]
structure BasicSetup (V : Type u) [CommRing V] where
  /-- The ideal `m` of the basic setup. -/
  ideal : Ideal V
  /-- The ideal is idempotent: `m * m = m` in the semiring `Ideal V`. -/
  isIdempotentElem : IsIdempotentElem ideal
  /-- The `V`-module `m~ = m ⊗[V] m` is flat. -/
  flat_tilde : Module.Flat V (ideal ⊗[V] ideal)

namespace BasicSetup

variable {V : Type u} [CommRing V] (S : BasicSetup V)

/-! ### The module `m~` -/

/-- The `V`-module `m~ = m ⊗[V] m` of a basic setup (Gabber–Ramero (2.1.1)). -/
abbrev tilde : Type u := S.ideal ⊗[V] S.ideal

instance : Module.Flat V S.tilde := S.flat_tilde

/-- The multiplication map `m~ → V`, `x ⊗ y ↦ x * y`. -/
noncomputable def tildeMul : S.tilde →ₗ[V] V := Submodule.mulMap S.ideal S.ideal

@[simp]
theorem tildeMul_tmul (x y : S.ideal) : S.tildeMul (x ⊗ₜ y) = x * y :=
  Submodule.mulMap_tmul _ _ x y

/-- The image of the multiplication map `m~ → V` is `m`, because `m * m = m`. -/
@[simp]
theorem range_tildeMul : LinearMap.range S.tildeMul = S.ideal :=
  (Submodule.mulMap_range S.ideal S.ideal).trans S.isIdempotentElem.eq

/-- Every element of `m` is the image of an element of `m~` under the multiplication map. -/
theorem exists_tildeMul_eq {ε : V} (hε : ε ∈ S.ideal) : ∃ t, S.tildeMul t = ε :=
  LinearMap.mem_range.mp (S.range_tildeMul.ge hε)

/-- Induction principle for elements of `m`, using `m = m * m`: a property that holds for all
products `a * b` with `a, b ∈ m` and is closed under addition holds on `m`. -/
@[elab_as_elim]
theorem mul_induction_on {p : V → Prop} {ε : V} (hε : ε ∈ S.ideal)
    (mul : ∀ a ∈ S.ideal, ∀ b ∈ S.ideal, p (a * b)) (add : ∀ x y, p x → p y → p (x + y)) :
    p ε :=
  Submodule.mul_induction_on (C := p) (by rwa [S.isIdempotentElem.eq]) mul add

/-- The multiplication map `m~ → m`, `x ⊗ y ↦ x * y`, which is surjective because `m * m = m`. -/
noncomputable def tildeToIdeal : S.tilde →ₗ[V] S.ideal :=
  (LinearEquiv.ofEq _ _ S.isIdempotentElem.eq).toLinearMap ∘ₗ Submodule.mulMap' S.ideal S.ideal

@[simp]
theorem coe_tildeToIdeal (t : S.tilde) : (S.tildeToIdeal t : V) = S.tildeMul t :=
  -- `Submodule.mulMap'` and `LinearEquiv.ofEq` only restrict the codomain of `Submodule.mulMap`.
  (rfl)

@[simp]
theorem tildeToIdeal_tmul (x y : S.ideal) :
    S.tildeToIdeal (x ⊗ₜ y) = ⟨x * y, S.ideal.mul_mem_left _ y.property⟩ :=
  Subtype.ext (by simp)

theorem tildeToIdeal_surjective : Function.Surjective S.tildeToIdeal := by
  rw [tildeToIdeal, LinearMap.coe_comp]
  exact (LinearEquiv.surjective _).comp (Submodule.mulMap'_surjective S.ideal S.ideal)

/-- If `m` is a flat `V`-module, the multiplication map `m~ → m` is bijective (Gabber–Ramero
(2.1.3)): an ideal contained in `V = 1` is linearly disjoint from every flat submodule. -/
theorem tildeToIdeal_bijective_of_flat [Module.Flat V S.ideal] :
    Function.Bijective S.tildeToIdeal := by
  have H : S.ideal.LinearDisjoint S.ideal :=
    .of_left_le_one_of_flat S.ideal S.ideal (le_top.trans Ideal.one_eq_top.ge)
  refine ⟨fun s t hst ↦ H.injective ?_, S.tildeToIdeal_surjective⟩
  simpa only [coe_tildeToIdeal, tildeMul] using congrArg Subtype.val hst

/-- The two ways of letting `m~` act on itself agree: `(s₁ * s₂) • t = (t₁ * t₂) • s` for
`s = s₁ ⊗ s₂` and `t = t₁ ⊗ t₂` in `m~`. -/
theorem tildeMul_smul_comm (s t : S.tilde) : S.tildeMul s • t = S.tildeMul t • s := by
  induction s using TensorProduct.inductionOn with
  | add s s' hs hs' => rw [map_add, add_smul, hs, hs', smul_add]
  | tmul c d =>
    induction t using TensorProduct.inductionOn with
    | add t t' ht ht' => rw [smul_add, ht, ht', map_add, add_smul]
    | tmul a b =>
      -- Both sides equal `c ⊗ (d * a * b)`.
      have h₁ : ((c : V) * d) • a = ((d : V) * a) • c :=
        Subtype.ext <| by simp only [Submodule.coe_smul, smul_eq_mul]; ring
      have h₂ : ((d : V) * a) • b = ((a : V) * b) • d :=
        Subtype.ext <| by simp only [Submodule.coe_smul, smul_eq_mul]; ring
      rw [tildeMul_tmul, tildeMul_tmul, smul_tmul', h₁, smul_tmul, h₂, tmul_smul]

/-! ### `m~` is an idempotent module -/

/-- The map `m~ ⊗[V] m → m~`, `t ⊗ z ↦ z • t`, is injective because `m~` is flat and surjective
because `m * m = m`. -/
private theorem bijective_rid_comp_lTensor_subtype :
    Function.Bijective
      ((TensorProduct.rid V S.tilde).toLinearMap ∘ₗ S.ideal.subtype.lTensor S.tilde) := by
  refine ⟨(TensorProduct.rid V S.tilde).injective.comp
    (Module.Flat.lTensor_preserves_injective_linearMap _ S.ideal.injective_subtype), ?_⟩
  rw [← LinearMap.range_eq_top, eq_top_iff, ← TensorProduct.span_tmul_eq_top, Submodule.span_le]
  rintro _ ⟨a, b, rfl⟩
  obtain ⟨u, rfl⟩ := S.tildeToIdeal_surjective a
  induction u using TensorProduct.inductionOn with
  | add u u' hu hu' => rw [map_add, add_tmul]; exact add_mem hu hu'
  | tmul x y =>
    refine ⟨(x ⊗ₜ b) ⊗ₜ y, ?_⟩
    have hxy : (y : V) • x = S.tildeToIdeal (x ⊗ₜ y) :=
      Subtype.ext (by simp [mul_comm])
    simp [smul_tmul', hxy]

/-- The linear equivalence `m~ ⊗[V] m ≃ m~`, `t ⊗ z ↦ z • t`: `m~` is an idempotent module. -/
noncomputable def tildeTensorIdealEquiv : S.tilde ⊗[V] S.ideal ≃ₗ[V] S.tilde :=
  LinearEquiv.ofBijective _ S.bijective_rid_comp_lTensor_subtype

@[simp]
theorem tildeTensorIdealEquiv_tmul (t : S.tilde) (z : S.ideal) :
    S.tildeTensorIdealEquiv (t ⊗ₜ z) = (z : V) • t := by
  rw [tildeTensorIdealEquiv, LinearEquiv.ofBijective_apply]
  simp

/-- The map `m ⊗[V] m~ → m~`, `z ⊗ t ↦ z • t`, is injective because `m~` is flat. -/
private theorem injective_lid_comp_rTensor_subtype :
    Function.Injective
      ((TensorProduct.lid V S.tilde).toLinearMap ∘ₗ S.ideal.subtype.rTensor S.tilde) :=
  (TensorProduct.lid V S.tilde).injective.comp
    (Module.Flat.rTensor_preserves_injective_linearMap _ S.ideal.injective_subtype)

/-- The tensor factors of `m~ = m ⊗[V] m` commute: `x ⊗ y = y ⊗ x` (Gabber–Ramero, Claim 2.1.10).
-/
theorem tmul_comm (x y : S.ideal) : (x ⊗ₜ[V] y : S.tilde) = y ⊗ₜ x := by
  -- First, `x ⊗ (y ⊗ z) = y ⊗ (x ⊗ z)` in `m ⊗[V] m~`, as both have image `(x * y) ⊗ z` in `m~`.
  have h₁ (x y z : S.ideal) : x ⊗ₜ[V] (y ⊗ₜ[V] z) = y ⊗ₜ[V] (x ⊗ₜ[V] z) := by
    refine S.injective_lid_comp_rTensor_subtype ?_
    have hxy : (x : V) • y = (y : V) • x := Subtype.ext (by simp [mul_comm])
    simp [smul_tmul', hxy]
  -- Hence swapping the factors of `m~` is the identity on `m~ ⊗[V] m`, and so on `m~`, since
  -- `m~ ⊗[V] m → m~` is surjective.
  have h₂ : (TensorProduct.comm V S.ideal S.ideal).toLinearMap.rTensor S.ideal = LinearMap.id :=
    TensorProduct.ext_threefold fun x y z ↦
      (TensorProduct.assoc V S.ideal S.ideal S.ideal).injective (by simpa using h₁ y x z)
  have h₃ (w : S.tilde ⊗[V] S.ideal) :
      TensorProduct.comm V S.ideal S.ideal (S.tildeTensorIdealEquiv w) =
        S.tildeTensorIdealEquiv ((TensorProduct.comm V S.ideal S.ideal).toLinearMap.rTensor
          S.ideal w) := by
    induction w using TensorProduct.inductionOn with
    | add w w' hw hw' => simp only [map_add, hw, hw']
    | tmul t z => simp
  obtain ⟨w, hw⟩ := S.tildeTensorIdealEquiv.surjective (x ⊗ₜ y)
  have h₄ := h₃ w
  rw [h₂, LinearMap.id_apply, hw, TensorProduct.comm_tmul] at h₄
  exact h₄.symm

/-! ### Almost zero modules -/

/-- A `V`-module `M` is *almost zero* for the basic setup `S` if it is killed by the ideal `m`
(Gabber–Ramero (2.1.3)), that is, if it is `m`-torsion in the sense of
`Module.IsTorsionBySet`. -/
def IsAlmostZero (M : Type*) [AddCommGroup M] [Module V M] : Prop :=
  Module.IsTorsionBySet V M S.ideal

variable {S} in
theorem isAlmostZero_iff_isTorsionBySet {M : Type*} [AddCommGroup M] [Module V M] :
    S.IsAlmostZero M ↔ Module.IsTorsionBySet V M S.ideal :=
  Iff.rfl

variable {S} in
theorem isAlmostZero_iff {M : Type*} [AddCommGroup M] [Module V M] :
    S.IsAlmostZero M ↔ ∀ ε ∈ S.ideal, ∀ x : M, ε • x = 0 :=
  ⟨fun h ε hε x ↦ @h x ⟨ε, hε⟩, fun h x ε ↦ h ε ε.property x⟩

variable {S} in
theorem isAlmostZero_iff_le_annihilator {M : Type*} [AddCommGroup M] [Module V M] :
    S.IsAlmostZero M ↔ S.ideal ≤ Module.annihilator V M :=
  Module.isTorsionBySet_iff_subset_annihilator V M

variable {S} in
theorem IsAlmostZero.smul_eq_zero {M : Type*} [AddCommGroup M] [Module V M]
    (h : S.IsAlmostZero M) {ε : V} (hε : ε ∈ S.ideal) (x : M) : ε • x = 0 :=
  isAlmostZero_iff.mp h ε hε x

@[simp]
theorem isAlmostZero_of_subsingleton {M : Type*} [AddCommGroup M] [Module V M]
    [Subsingleton M] : S.IsAlmostZero M :=
  isAlmostZero_iff.mpr fun _ _ _ ↦ Subsingleton.elim _ _

/-- The quotient `M ⧸ m • M` is almost zero. -/
theorem isAlmostZero_quotient_smul_top (M : Type*) [AddCommGroup M] [Module V M] :
    S.IsAlmostZero (M ⧸ S.ideal • (⊤ : Submodule V M)) :=
  Module.isTorsionBySet_quotient_ideal_smul M S.ideal

/-- The quotient `V ⧸ m` is almost zero. -/
@[simp]
theorem isAlmostZero_quotient : S.IsAlmostZero (V ⧸ S.ideal) :=
  (Module.isTorsionBySet_quotient_iff _ _).mpr fun _ _ hε ↦ S.ideal.mul_mem_right _ hε

variable {S} in
/-- An almost zero module is killed by every ideal contained in `m`. -/
theorem IsAlmostZero.smul_top_eq_bot {M : Type*} [AddCommGroup M] [Module V M]
    (h : S.IsAlmostZero M) {I : Ideal V} (hI : I ≤ S.ideal) : I • (⊤ : Submodule V M) = ⊥ :=
  Submodule.le_annihilator_iff.mp <| by
    rw [Submodule.annihilator_top]
    exact hI.trans (isAlmostZero_iff_le_annihilator.mp h)

variable {S} in
/-- An almost zero submodule is killed by every ideal contained in `m`. -/
theorem IsAlmostZero.smul_eq_bot {M : Type*} [AddCommGroup M] [Module V M] {p : Submodule V M}
    (h : S.IsAlmostZero p) {I : Ideal V} (hI : I ≤ S.ideal) : I • p = ⊥ :=
  Submodule.le_annihilator_iff.mp (hI.trans (isAlmostZero_iff_le_annihilator.mp h))

variable {S} in
/-- If `M ⧸ p` is almost zero, then every ideal contained in `m` multiplies `M` into `p`. -/
theorem IsAlmostZero.smul_top_le {M : Type*} [AddCommGroup M] [Module V M] {p : Submodule V M}
    (h : S.IsAlmostZero (M ⧸ p)) {I : Ideal V} (hI : I ≤ S.ideal) :
    I • (⊤ : Submodule V M) ≤ p :=
  Submodule.smul_le.mpr fun _ hε x _ ↦ (Module.isTorsionBySet_quotient_iff _ _).mp h x _ (hI hε)

variable {S} in
/-- A module that embeds into an almost zero module is almost zero; in particular, so is every
submodule of an almost zero module. -/
theorem IsAlmostZero.of_injective {M N : Type*} [AddCommGroup M] [Module V M] [AddCommGroup N]
    [Module V N] (h : S.IsAlmostZero N) {f : M →ₗ[V] N} (hf : Function.Injective f) :
    S.IsAlmostZero M :=
  isAlmostZero_iff.mpr fun ε hε x ↦ hf <| by rw [map_smul, h.smul_eq_zero hε, map_zero]

variable {S} in
/-- A quotient of an almost zero module is almost zero. -/
theorem IsAlmostZero.of_surjective {M N : Type*} [AddCommGroup M] [Module V M] [AddCommGroup N]
    [Module V N] (h : S.IsAlmostZero M) {f : M →ₗ[V] N} (hf : Function.Surjective f) :
    S.IsAlmostZero N :=
  isAlmostZero_iff.mpr fun ε hε y ↦ by
    obtain ⟨x, rfl⟩ := hf y
    rw [← map_smul, h.smul_eq_zero hε, map_zero]

/-- Being almost zero is invariant under linear equivalence. -/
theorem _root_.LinearEquiv.isAlmostZero_iff {M N : Type*} [AddCommGroup M] [Module V M]
    [AddCommGroup N] [Module V N] (e : M ≃ₗ[V] N) : S.IsAlmostZero M ↔ S.IsAlmostZero N :=
  ⟨fun h ↦ h.of_surjective e.surjective, fun h ↦ h.of_injective e.injective⟩

variable {S} in
/-- A tensor product with an almost zero module is almost zero. -/
theorem IsAlmostZero.tensorProduct {M : Type*} [AddCommGroup M] [Module V M]
    (P : Type*) [AddCommGroup P] [Module V P] (h : S.IsAlmostZero M) :
    S.IsAlmostZero (P ⊗[V] M) := by
  refine isAlmostZero_iff.mpr fun ε hε t ↦ ?_
  induction t using TensorProduct.inductionOn with
  | tmul p x => rw [← tmul_smul, h.smul_eq_zero hε, tmul_zero]
  | add t t' ht ht' => rw [smul_add, ht, ht', add_zero]

variable {S} in
/-- The module of linear maps out of an almost zero module is almost zero. -/
theorem IsAlmostZero.linearMap_of_domain {M : Type*} [AddCommGroup M] [Module V M]
    (N : Type*) [AddCommGroup N] [Module V N] (h : S.IsAlmostZero M) :
    S.IsAlmostZero (M →ₗ[V] N) :=
  isAlmostZero_iff.mpr fun ε hε f ↦ LinearMap.ext fun x ↦ by
    rw [LinearMap.smul_apply, ← map_smul, h.smul_eq_zero hε, map_zero, LinearMap.zero_apply]

variable {S} in
/-- The module of linear maps into an almost zero module is almost zero. -/
theorem IsAlmostZero.linearMap_of_codomain (M : Type*) [AddCommGroup M] [Module V M]
    {N : Type*} [AddCommGroup N] [Module V N] (h : S.IsAlmostZero N) :
    S.IsAlmostZero (M →ₗ[V] N) :=
  isAlmostZero_iff.mpr fun ε hε f ↦ LinearMap.ext fun x ↦ by
    rw [LinearMap.smul_apply, h.smul_eq_zero hε, LinearMap.zero_apply]

/-- If `m ⊗[V] N` is killed by `m` then it vanishes: every element of `m` is a sum of products
of two elements of `m`. -/
private theorem subsingleton_ideal_tensor_of_isAlmostZero (N : Type*) [AddCommGroup N]
    [Module V N] (h : S.IsAlmostZero (S.ideal ⊗[V] N)) : Subsingleton (S.ideal ⊗[V] N) := by
  have hzero : S.tildeToIdeal.rTensor N = 0 := by
    refine TensorProduct.ext' fun t x ↦ ?_
    induction t using TensorProduct.inductionOn with
    | tmul a b =>
      have hab : S.tildeToIdeal (a ⊗ₜ b) = (a : V) • b := Subtype.ext (by simp)
      rw [LinearMap.rTensor_tmul, hab, ← smul_tmul', h.smul_eq_zero a.property,
          LinearMap.zero_apply]
    | add t t' ht ht' => simp_all [add_tmul]
  refine ⟨fun y y' ↦ ?_⟩
  obtain ⟨y, rfl⟩ := LinearMap.rTensor_surjective N S.tildeToIdeal_surjective y
  obtain ⟨y', rfl⟩ := LinearMap.rTensor_surjective N S.tildeToIdeal_surjective y'
  rw [hzero, LinearMap.zero_apply, LinearMap.zero_apply]

/-- A module `M` is almost zero iff `m ⊗[V] M = 0` (Gabber–Ramero Remark 2.1.4(i)). -/
theorem isAlmostZero_iff_subsingleton_ideal_tensor (M : Type*) [AddCommGroup M] [Module V M] :
    S.IsAlmostZero M ↔ Subsingleton (S.ideal ⊗[V] M) := by
  refine ⟨fun h ↦ S.subsingleton_ideal_tensor_of_isAlmostZero M (h.tensorProduct _),
    fun h ↦ isAlmostZero_iff.mpr fun ε hε x ↦ ?_⟩
  have := congrArg ((TensorProduct.lid V M).toLinearMap ∘ₗ S.ideal.subtype.rTensor M)
    (Subsingleton.elim ((⟨ε, hε⟩ : S.ideal) ⊗ₜ[V] x) 0)
  simpa using this

/-- A module `M` is almost zero iff `m~ ⊗[V] M = 0` (Gabber–Ramero Remark 2.1.4(i)). -/
theorem isAlmostZero_iff_subsingleton_tilde_tensor (M : Type*) [AddCommGroup M] [Module V M] :
    S.IsAlmostZero M ↔ Subsingleton (S.tilde ⊗[V] M) := by
  rw [(TensorProduct.assoc V S.ideal S.ideal M).toEquiv.subsingleton_congr,
    ← isAlmostZero_iff_subsingleton_ideal_tensor]
  refine ⟨fun h ↦ h.tensorProduct _, fun h ↦ ?_⟩
  have := S.subsingleton_ideal_tensor_of_isAlmostZero M h
  exact (S.isAlmostZero_iff_subsingleton_ideal_tensor M).mpr this

/-- The almost zero `V`-modules, as an object property of `ModuleCat V`. -/
def almostZero : CategoryTheory.ObjectProperty (ModuleCat.{v} V) := fun M ↦ S.IsAlmostZero M

@[simp]
theorem almostZero_iff (M : ModuleCat.{v} V) : S.almostZero M ↔ S.IsAlmostZero M :=
  Iff.rfl

/-- The almost zero modules are precisely the modules annihilated by `S.ideal`. -/
theorem almostZero_eq_isTorsionBySet :
    (S.almostZero : CategoryTheory.ObjectProperty (ModuleCat.{v} V)) =
      fun M : ModuleCat.{v} V ↦ Module.IsTorsionBySet V M (S.ideal : Set V) :=
  funext fun M ↦ propext ((S.almostZero_iff M).trans isAlmostZero_iff_isTorsionBySet)

instance : S.almostZero.IsClosedUnderIsomorphisms :=
  ⟨fun e h ↦ (e.toLinearEquiv.isAlmostZero_iff S).mp h⟩

/-! ### Almost isomorphisms -/

/-- A linear map is an *almost isomorphism* if its kernel and its cokernel are almost zero
(Gabber–Ramero (2.1.3)). -/
def IsAlmostIso {M N : Type*} [AddCommGroup M] [Module V M] [AddCommGroup N] [Module V N]
    (f : M →ₗ[V] N) : Prop :=
  S.IsAlmostZero (LinearMap.ker f) ∧ S.IsAlmostZero (N ⧸ LinearMap.range f)

section IsAlmostIso

variable {M N : Type*} [AddCommGroup M] [Module V M] [AddCommGroup N] [Module V N]

variable {S} in
theorem isAlmostIso_iff {f : M →ₗ[V] N} :
    S.IsAlmostIso f ↔ S.IsAlmostZero (LinearMap.ker f) ∧ S.IsAlmostZero (N ⧸ LinearMap.range f) :=
  Iff.rfl

variable {S} in
/-- The product of a family of linear almost isomorphisms is an almost isomorphism.
Its kernel and cokernel are products of the corresponding almost zero modules. -/
theorem isAlmostIso_piMap {ι : Type*} {M N : ι → Type*}
    [∀ i, AddCommGroup (M i)] [∀ i, _root_.Module V (M i)]
    [∀ i, AddCommGroup (N i)] [∀ i, _root_.Module V (N i)]
    {f : ∀ i, M i →ₗ[V] N i} (hf : ∀ i, S.IsAlmostIso (f i)) :
    S.IsAlmostIso (LinearMap.piMap f) := by
  rw [isAlmostIso_iff, (LinearMap.kerPiMapEquiv f).isAlmostZero_iff S,
    (LinearMap.cokerPiMapEquiv f).isAlmostZero_iff S]
  constructor
  · exact isAlmostZero_iff.mpr fun _ hε x ↦
      funext fun i ↦ (isAlmostIso_iff.mp (hf i)).1.smul_eq_zero hε (x i)
  · exact isAlmostZero_iff.mpr fun _ hε x ↦
      funext fun i ↦ (isAlmostIso_iff.mp (hf i)).2.smul_eq_zero hε (x i)

/-- A bijective linear map is an almost isomorphism for every basic setup. -/
theorem isAlmostIso_of_bijective {f : M →ₗ[V] N} (hf : Function.Bijective f) : S.IsAlmostIso f := by
  have : Subsingleton (LinearMap.ker f) := by
    rw [Submodule.subsingleton_iff_eq_bot]; exact LinearMap.ker_eq_bot.mpr hf.1
  have : Subsingleton (N ⧸ LinearMap.range f) := by
    rw [Submodule.Quotient.subsingleton_iff]; exact LinearMap.range_eq_top.mpr hf.2
  exact ⟨S.isAlmostZero_of_subsingleton, S.isAlmostZero_of_subsingleton⟩

/-- The inclusion `m → V` is an almost isomorphism, although it is not surjective unless
`m = V`. -/
@[simp]
theorem isAlmostIso_subtype : S.IsAlmostIso S.ideal.subtype := by
  have : Subsingleton (LinearMap.ker S.ideal.subtype) := by
    rw [Submodule.ker_subtype]; infer_instance
  rw [isAlmostIso_iff, Submodule.range_subtype]
  exact ⟨S.isAlmostZero_of_subsingleton, S.isAlmostZero_quotient⟩

variable {S} in
/-- The kernel of a linear map is almost zero iff the map becomes injective after tensoring with
the flat module `m~`. -/
theorem isAlmostZero_ker_iff_injective_lTensor_tilde {f : M →ₗ[V] N} :
    S.IsAlmostZero (LinearMap.ker f) ↔ Function.Injective (f.lTensor S.tilde) := by
  rw [isAlmostZero_iff_subsingleton_tilde_tensor,
    (LinearMap.tensorKerEquiv V S.tilde f).toEquiv.subsingleton_congr,
    Submodule.subsingleton_iff_eq_bot]
  exact LinearMap.ker_eq_bot (M := S.tilde ⊗[V] M) (M₂ := S.tilde ⊗[V] N)

variable {S} in
/-- The cokernel of a linear map is almost zero iff the map becomes surjective after tensoring with
`m~`. -/
theorem isAlmostZero_quotient_range_iff_surjective_lTensor_tilde {f : M →ₗ[V] N} :
    S.IsAlmostZero (N ⧸ LinearMap.range f) ↔ Function.Surjective (f.lTensor S.tilde) := by
  rw [isAlmostZero_iff_subsingleton_tilde_tensor,
    ← (lTensor.equiv S.tilde f.exact_map_mkQ_range
      (Submodule.mkQ_surjective _)).toEquiv.subsingleton_congr]
  exact Submodule.Quotient.subsingleton_iff.trans LinearMap.range_eq_top

variable {S} in
/-- **A linear map is an almost isomorphism iff it becomes bijective after tensoring with `m~`.** -/
theorem isAlmostIso_iff_lTensor_bijective {f : M →ₗ[V] N} :
    S.IsAlmostIso f ↔ Function.Bijective (f.lTensor S.tilde) := by
  rw [isAlmostIso_iff, isAlmostZero_ker_iff_injective_lTensor_tilde,
    isAlmostZero_quotient_range_iff_surjective_lTensor_tilde, Function.Bijective]

variable {S} in
/-- Tensoring with `m~` turns an almost isomorphism into a bijection. -/
theorem IsAlmostIso.lTensor_bijective {f : M →ₗ[V] N} (hf : S.IsAlmostIso f) :
    Function.Bijective (f.lTensor S.tilde) :=
  isAlmostIso_iff_lTensor_bijective.mp hf

variable {S} in
/-- **Almost isomorphisms are stable under `P ⊗[V] −`** (Gabber–Ramero (2.2.5)). -/
theorem IsAlmostIso.lTensor {f : M →ₗ[V] N} (hf : S.IsAlmostIso f) (P : Type*) [AddCommGroup P]
    [Module V P] : S.IsAlmostIso (f.lTensor P) := by
  rw [isAlmostIso_iff_lTensor_bijective, f.lTensor_lTensor_comm P S.tilde,
    LinearMap.coe_comp, LinearMap.coe_comp]
  refine (LinearEquiv.bijective _).comp (Function.Bijective.comp ?_ (LinearEquiv.bijective _))
  exact ((LinearEquiv.ofBijective _ hf.lTensor_bijective).lTensor P).bijective

variable {S} in
/-- **Almost isomorphisms are stable under `− ⊗[V] P`** (Gabber–Ramero (2.2.5)). -/
theorem IsAlmostIso.rTensor {f : M →ₗ[V] N} (hf : S.IsAlmostIso f) (P : Type*) [AddCommGroup P]
    [Module V P] : S.IsAlmostIso (f.rTensor P) := by
  have : (f.rTensor P).lTensor S.tilde = (TensorProduct.assoc V S.tilde N P).toLinearMap ∘ₗ
      (f.lTensor S.tilde).rTensor P ∘ₗ (TensorProduct.assoc V S.tilde M P).symm.toLinearMap := by
    ext; simp
  rw [isAlmostIso_iff_lTensor_bijective, this, LinearMap.coe_comp, LinearMap.coe_comp]
  refine (LinearEquiv.bijective _).comp (Function.Bijective.comp ?_ (LinearEquiv.bijective _))
  exact ((LinearEquiv.ofBijective _ hf.lTensor_bijective).rTensor P).bijective

variable {S} in
/-- An almost isomorphism is invertible up to every element of `m`: for `δ ∈ m` there is a
linear map `g` in the opposite direction with `f ∘ g = δ • id` and `g ∘ f = δ • id`. -/
theorem IsAlmostIso.exists_comp_eq_smul_id {f : M →ₗ[V] N} (hf : S.IsAlmostIso f) {δ : V}
    (hδ : δ ∈ S.ideal) :
    ∃ g : N →ₗ[V] M, f ∘ₗ g = δ • LinearMap.id ∧ g ∘ₗ f = δ • LinearMap.id := by
  obtain ⟨hker, hcoker⟩ := isAlmostIso_iff.mp hf
  refine S.mul_induction_on hδ (fun b hb c hc ↦ ?_) fun x y hx hy ↦ ?_
  · let g := f.scaledInverse (isAlmostZero_iff_le_annihilator.mp hker hc)
      (isAlmostZero_iff_le_annihilator.mp hcoker hb)
    exact ⟨g, by ext; simp [g], by ext; simp [g]⟩
  · obtain ⟨g₁, hg₁, hg₁'⟩ := hx
    obtain ⟨g₂, hg₂, hg₂'⟩ := hy
    exact ⟨g₁ + g₂, by rw [LinearMap.comp_add, hg₁, hg₂, add_smul],
      by rw [LinearMap.add_comp, hg₁', hg₂', add_smul]⟩

end IsAlmostIso

/-! ### The classical and the zero setups -/

/-- For `m = V`, the module `m~ = V ⊗[V] V` is flat. -/
theorem flat_tilde_top : Module.Flat V ((⊤ : Ideal V) ⊗[V] (⊤ : Ideal V)) :=
  .of_linearEquiv (LinearEquiv.ofBijective _ Submodule.mulMap_top_top_bijective)

variable (V) in
/-- The classical setup `(V, V)`, for which almost mathematics is ordinary commutative algebra
(Gabber–Ramero Example 2.1.2(ii)). -/
def classical : BasicSetup V where
  ideal := ⊤
  isIdempotentElem := Ideal.top_mul ⊤
  flat_tilde := flat_tilde_top

@[simp]
theorem classical_ideal : (classical V).ideal = ⊤ :=
  (rfl)

variable {S} in
/-- A basic setup whose ideal contains a unit is the classical setup. -/
theorem eq_classical_of_isUnit_mem {ε : V} (hε : ε ∈ S.ideal)
    (hu : IsUnit ε) : S = classical V := by
  ext1
  exact Ideal.eq_top_of_isUnit_mem S.ideal hε hu

variable (V) in
/-- The zero setup `(V, 0)`: the zero ideal is idempotent and `m~ = 0` is flat. Every module is
almost zero for it. -/
def zero : BasicSetup V where
  ideal := ⊥
  isIdempotentElem := Ideal.bot_mul ⊥
  flat_tilde := inferInstance

@[simp]
theorem zero_ideal : (zero V).ideal = ⊥ :=
  (rfl)

/-- For the classical setup, the multiplication map `m~ → m` is bijective. -/
theorem classical_tildeToIdeal_bijective : Function.Bijective (classical V).tildeToIdeal :=
  -- `(classical V).tildeMul` is `Submodule.mulMap ⊤ ⊤`, and `coe_tildeToIdeal` holds by `rfl`.
  ⟨fun _ _ hst ↦ Submodule.mulMap_top_top_bijective.1 (congrArg Subtype.val hst),
    (classical V).tildeToIdeal_surjective⟩

/-- For the classical setup, the multiplication map `m~ → V` is bijective. -/
theorem classical_tildeMul_bijective : Function.Bijective (classical V).tildeMul :=
  -- `(classical V).tildeMul` is `Submodule.mulMap ⊤ ⊤`.
  Submodule.mulMap_top_top_bijective

/-- The ideal of the zero setup is zero; hence `(zero V).tilde` is zero as well. -/
instance : Subsingleton (zero V).ideal :=
  Submodule.subsingleton_iff_eq_bot.mpr zero_ideal

/-- For the zero setup, `m~ = 0`, so the multiplication map `m~ → V` is zero. -/
@[simp]
theorem zero_tildeMul : (zero V).tildeMul = 0 :=
  Subsingleton.elim _ _

/-- For the zero setup, the multiplication map `m~ → m` is bijective, both sides being zero. -/
theorem zero_tildeToIdeal_bijective : Function.Bijective (zero V).tildeToIdeal :=
  ⟨Function.injective_of_subsingleton _, fun _ ↦ ⟨0, Subsingleton.elim _ _⟩⟩

section ClassicalZero

variable {M N : Type*} [AddCommGroup M] [Module V M] [AddCommGroup N] [Module V N]

/-- For the classical setup, almost zero means zero. -/
@[simp]
theorem isAlmostZero_classical_iff : (classical V).IsAlmostZero M ↔ Subsingleton M := by
  refine ⟨fun h ↦ ⟨fun x y ↦ ?_⟩, fun _ ↦ isAlmostZero_of_subsingleton _⟩
  rw [← one_smul V x, ← one_smul V y, h.smul_eq_zero (by simp), h.smul_eq_zero (by simp)]

/-- For the classical setup, an almost isomorphism is a bijective linear map. -/
@[simp]
theorem isAlmostIso_classical_iff {f : M →ₗ[V] N} :
    (classical V).IsAlmostIso f ↔ Function.Bijective f := by
  simp only [isAlmostIso_iff, isAlmostZero_classical_iff, Submodule.subsingleton_iff_eq_bot,
    Submodule.Quotient.subsingleton_iff, LinearMap.ker_eq_bot, LinearMap.range_eq_top,
    Function.Bijective]

/-- For the zero setup, every module is almost zero. -/
@[simp]
theorem isAlmostZero_zero : (zero V).IsAlmostZero M :=
  isAlmostZero_iff.mpr fun ε hε x ↦ by
    rw [zero_ideal, Ideal.mem_bot] at hε
    rw [hε, zero_smul]

/-- For the zero setup, every linear map is an almost isomorphism. -/
@[simp]
theorem isAlmostIso_zero (f : M →ₗ[V] N) : (zero V).IsAlmostIso f :=
  ⟨isAlmostZero_zero, isAlmostZero_zero⟩

end ClassicalZero

/-! ### Base change -/

section BaseChange

variable (W : Type*) [CommRing W] [Algebra V W]

/-- `mW ⊗[W] mW ≅ W ⊗[V] m~` is flat (Gabber–Ramero Remark 2.1.4(ii)). -/
theorem flat_tilde_map :
    Module.Flat W (S.ideal.map (algebraMap V W) ⊗[W] S.ideal.map (algebraMap V W)) :=
  .of_linearEquiv (Ideal.baseChangeTensorSelfEquiv W S.isIdempotentElem).symm

/-- The base change `(W, mW)` of a basic setup along `V → W` (Gabber–Ramero Remark 2.1.4(ii)). -/
def baseChange : BasicSetup W where
  ideal := S.ideal.map (algebraMap V W)
  isIdempotentElem := S.isIdempotentElem.map (Ideal.mapHom (algebraMap V W))
  flat_tilde := S.flat_tilde_map W

@[simp]
theorem baseChange_ideal : (S.baseChange W).ideal = S.ideal.map (algebraMap V W) :=
  (rfl)

variable {S W} in
/-- A module over a `V`-algebra `W` is almost zero for the setup `(W, mW)` iff it is killed by the
image of `m`. -/
theorem isAlmostZero_baseChange_iff {X : Type*} [AddCommGroup X] [Module W X] :
    (S.baseChange W).IsAlmostZero X ↔ ∀ ε ∈ S.ideal, ∀ x : X, algebraMap V W ε • x = 0 := by
  rw [isAlmostZero_iff_le_annihilator, baseChange_ideal, Ideal.map_le_iff_le_comap]
  simp [IsMemLE.le_iff_mem_imp_mem, Module.mem_annihilator]

variable {S W} in
/-- A linear map of modules over a `V`-algebra `W` is an almost isomorphism for the setup `(W, mW)`
iff it is an almost isomorphism of `V`-modules. -/
theorem isAlmostIso_baseChange_iff {X Y : Type*} [AddCommGroup X] [Module W X] [Module V X]
    [IsScalarTower V W X] [AddCommGroup Y] [Module W Y] [Module V Y] [IsScalarTower V W Y]
    {f : X →ₗ[W] Y} : (S.baseChange W).IsAlmostIso f ↔ S.IsAlmostIso (f.restrictScalars V) := by
  rw [isAlmostIso_iff, isAlmostIso_iff, LinearMap.ker_restrictScalars,
    LinearMap.range_restrictScalars,
    (((LinearMap.ker f).restrictScalarsEquiv V W X).restrictScalars V).isAlmostZero_iff S,
    (Submodule.Quotient.restrictScalarsEquiv V (LinearMap.range f)).isAlmostZero_iff S,
    isAlmostZero_baseChange_iff, isAlmostZero_baseChange_iff]
  simp only [algebraMap_smul, isAlmostZero_iff]

/-- Base change preserves the classical setup. -/
@[simp]
theorem baseChange_classical : (classical V).baseChange W = classical W := by
  ext1; exact Ideal.map_top _

/-- Base change to `V ⧸ m` gives the zero setup. -/
theorem baseChange_quotient_eq_zero : S.baseChange (V ⧸ S.ideal) = zero (V ⧸ S.ideal) := by
  ext1; exact Ideal.map_quotient_self S.ideal

/-- Base change makes a basic setup classical iff its ideal generates the unit ideal in `W`. -/
@[simp]
theorem baseChange_eq_classical_iff :
    S.baseChange W = classical W ↔ S.ideal.map (algebraMap V W) = ⊤ := by
  simp [BasicSetup.ext_iff]

/-- Base change along `V → W` makes a basic setup classical whenever `mW = ⊤`. -/
theorem baseChange_eq_classical_of_map_eq_top (hW : S.ideal.map (algebraMap V W) = ⊤) :
    S.baseChange W = classical W :=
  (S.baseChange_eq_classical_iff W).mpr hW

/-- When an element of `m` is inverted in `W`, the extended ideal `mW` is the unit ideal. -/
theorem ideal_map_eq_top_of_isLocalization_away {ε : V} (hε : ε ∈ S.ideal)
    [IsLocalization.Away ε W] : S.ideal.map (algebraMap V W) = ⊤ :=
  Ideal.eq_top_of_isUnit_mem _ (Ideal.mem_map_of_mem _ hε)
    (IsLocalization.Away.algebraMap_isUnit ε)

/-- Inverting an element of `m` makes the setup classical (Gabber–Ramero Remark 2.1.4(ii)); this
includes `ε = 0`, where `V[1/ε] = 0`. -/
theorem baseChange_away_eq_classical {ε : V} (hε : ε ∈ S.ideal) [IsLocalization.Away ε W] :
    S.baseChange W = classical W :=
  S.baseChange_eq_classical_of_map_eq_top W (S.ideal_map_eq_top_of_isLocalization_away W hε)

end BaseChange

variable {S} in
/-- Base-changing an almost zero `V`-module to a `V`-algebra `W` in which `m` generates the unit
ideal gives a zero module. -/
theorem IsAlmostZero.subsingleton_tensorProduct {M : Type*} [AddCommGroup M] [Module V M]
    (hM : S.IsAlmostZero M) (W : Type*) [CommRing W] [Algebra V W]
    (hW : S.ideal.map (algebraMap V W) = ⊤) : Subsingleton (W ⊗[V] M) := by
  refine TauCeti.subsingleton_tensorProduct_of_isTorsionBySet_right (I := S.ideal) ?_
    (BasicSetup.isAlmostZero_iff_isTorsionBySet.mp hM)
  rw [Ideal.smul_top_eq_map, hW]
  rfl

variable {S} in
/-- Base-changing along a `V`-algebra `W` in which `m` generates the unit ideal turns an almost
isomorphism into a bijection. -/
theorem IsAlmostIso.bijective_lTensor {M N : Type*} [AddCommGroup M] [Module V M]
    [AddCommGroup N] [Module V N] {f : M →ₗ[V] N} (hf : S.IsAlmostIso f)
    (W : Type*) [CommRing W] [Algebra V W] (hW : S.ideal.map (algebraMap V W) = ⊤) :
    Function.Bijective (f.lTensor W) := by
  have h1 : (1 : W) ∈ S.ideal.map (algebraMap V W) := hW.ge Submodule.mem_top
  rw [Ideal.map] at h1
  obtain ⟨c, hc_supp, hc⟩ := (Finsupp.mem_span_image_iff_linearCombination W).mp h1
  choose h hh1 hh2 using fun (δ : S.ideal) ↦ hf.exists_comp_eq_smul_id δ.property
  let g : W ⊗[V] N → W ⊗[V] M := fun y ↦
    ∑ δ ∈ c.support.attach, c δ.val • (h ⟨δ.val, hc_supp δ.property⟩).lTensor W y
  have hsum : ∑ δ ∈ c.support.attach, c δ.val * algebraMap V W δ.val = 1 := by
    rw [Finset.sum_attach c.support (fun δ ↦ c δ * algebraMap V W δ)]
    simpa [Finsupp.linearCombination_apply, Finsupp.sum, smul_eq_mul] using hc
  refine Function.bijective_iff_has_inverse.mpr ⟨g, fun x ↦ ?_, fun y ↦ ?_⟩
  · simp only [g, LinearMap.lTensor_lTensor_of_comp_eq_smul f (h _) (hh2 _),
      ← IsScalarTower.algebraMap_smul (R := V) W, smul_smul, ← Finset.sum_smul, hsum, one_smul]
  · have hsmul (w : W) (z : W ⊗[V] M) : f.lTensor W (w • z) = w • f.lTensor W z :=
      (f.baseChange W).map_smul w z
    simp only [g, map_sum, hsmul, LinearMap.lTensor_lTensor_of_comp_eq_smul (h _) f (hh1 _),
      ← IsScalarTower.algebraMap_smul (R := V) W, smul_smul, ← Finset.sum_smul, hsum, one_smul]

/-! ### Conditions (A) and (B) -/

/-- Condition (A) of Gabber–Ramero (2.1.6): any two elements of `m` have a common divisor in `m`,
so that `m` is the directed union of the principal ideals generated by its elements. -/
def IsFilteredPrincipal : Prop :=
  ∀ x ∈ S.ideal, ∀ y ∈ S.ideal, ∃ z ∈ S.ideal, z ∣ x ∧ z ∣ y

/-- Condition (B) of Gabber–Ramero (2.1.6): for every `k ≥ 1`, the `k`-th powers of elements of
`m` generate `m`. -/
def PowersGenerate : Prop :=
  ∀ k : ℕ, 0 < k → Ideal.span ((fun x : V ↦ x ^ k) '' (S.ideal : Set V)) = S.ideal

variable {S}

theorem isFilteredPrincipal_iff :
    S.IsFilteredPrincipal ↔ ∀ x ∈ S.ideal, ∀ y ∈ S.ideal, ∃ z ∈ S.ideal, z ∣ x ∧ z ∣ y :=
  Iff.rfl

theorem powersGenerate_iff :
    S.PowersGenerate ↔
      ∀ k : ℕ, 0 < k → Ideal.span ((fun x : V ↦ x ^ k) '' (S.ideal : Set V)) = S.ideal :=
  Iff.rfl

/-- Under condition (A), every element of `m ^ k` is divisible by the `k`-th power of a single
element of `m`. -/
theorem IsFilteredPrincipal.exists_pow_dvd (h : S.IsFilteredPrincipal) :
    ∀ k : ℕ, ∀ x ∈ S.ideal ^ k, ∃ z ∈ S.ideal, z ^ k ∣ x
  | 0, x, _ => ⟨0, S.ideal.zero_mem, by simp⟩
  | k + 1, x, hx => by
    rw [pow_succ'] at hx
    refine Submodule.mul_induction_on hx (fun a ha b hb ↦ ?_) fun x y hx hy ↦ ?_
    · obtain ⟨z', hz', hz'b⟩ := h.exists_pow_dvd k b hb
      obtain ⟨z, hz, hza, hzz'⟩ := h a ha z' hz'
      exact ⟨z, hz, pow_succ' z k ▸ mul_dvd_mul hza ((pow_dvd_pow_of_dvd hzz' k).trans hz'b)⟩
    · obtain ⟨z₁, hz₁, hz₁x⟩ := hx
      obtain ⟨z₂, hz₂, hz₂y⟩ := hy
      obtain ⟨z, hz, hzz₁, hzz₂⟩ := h z₁ hz₁ z₂ hz₂
      exact ⟨z, hz, dvd_add ((pow_dvd_pow_of_dvd hzz₁ _).trans hz₁x)
        ((pow_dvd_pow_of_dvd hzz₂ _).trans hz₂y)⟩

/-- Under condition (A), a finitely generated ideal contained in `m` lies in the principal ideal
of a single element of `m`. -/
theorem IsFilteredPrincipal.exists_le_span_singleton (h : S.IsFilteredPrincipal) {K : Ideal V}
    (hK : K.FG) (hKm : K ≤ S.ideal) : ∃ z ∈ S.ideal, K ≤ Ideal.span {z} := by
  classical
  obtain ⟨s, rfl⟩ := hK
  induction s using Finset.induction_on with
  | empty => exact ⟨0, S.ideal.zero_mem, by simp⟩
  | insert x s _ ih =>
    rw [Finset.coe_insert, Ideal.span_insert] at hKm ⊢
    obtain ⟨z', hz', hsz'⟩ := ih (le_sup_right.trans hKm)
    obtain ⟨z, hz, hzx, hzz'⟩ :=
      h x (hKm (Submodule.mem_sup_left (Ideal.mem_span_singleton_self x))) z' hz'
    refine ⟨z, hz, sup_le ?_ (hsz'.trans ?_)⟩ <;>
      rw [Ideal.span_singleton_le_span_singleton]
    exacts [hzx, hzz']

/-- Under condition (A), an antitone property holds for every finitely generated subideal of
the setup ideal exactly when it holds for the principal ideals generated by its elements. -/
theorem IsFilteredPrincipal.forall_fg_iff_forall_span_singleton (h : S.IsFilteredPrincipal)
    {P : Ideal V → Prop} (hP : Antitone P) :
    (∀ K : Ideal V, K ≤ S.ideal → K.FG → P K) ↔
      ∀ ε ∈ S.ideal, P (Ideal.span {ε}) := by
  constructor
  · exact fun h ε hε ↦ h _ (by simpa [Ideal.span_le]) (Submodule.fg_span_singleton ε)
  · intro htest K hK hKfg
    obtain ⟨ε, hε, hKε⟩ := h.exists_le_span_singleton hKfg hK
    exact hP hKε (htest ε hε)

/-- Condition (A) implies condition (B) for the idempotent ideal of a basic setup
(Gabber–Ramero (2.1.6)): an element of `m = m ^ k` is divisible by `z ^ k` for some `z ∈ m`. -/
theorem IsFilteredPrincipal.powersGenerate (h : S.IsFilteredPrincipal) : S.PowersGenerate := by
  intro k hk
  refine le_antisymm (Ideal.span_le.mpr ?_) fun x hx ↦ ?_
  · rintro _ ⟨y, hy, rfl⟩
    exact S.ideal.pow_mem_of_mem hy k hk
  · rw [← S.isIdempotentElem.pow_eq hk.ne'] at hx
    obtain ⟨z, hz, hzx⟩ := h.exists_pow_dvd k x hx
    exact Ideal.mem_of_dvd _ hzx (Ideal.subset_span ⟨z, hz, rfl⟩)

end BasicSetup

end TauCeti.Almost
