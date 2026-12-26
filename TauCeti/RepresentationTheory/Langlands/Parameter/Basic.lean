/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.AlgebraicGroup.CommHopfAlgCat.HomConjugation
public import TauCeti.GroupTheory.CrossedCocycle.Splitting
public import TauCeti.RepresentationTheory.Langlands.LGroup.Semisimple
import TauCeti.GroupTheory.OrderOfElement.Cauchy
import TauCeti.RingTheory.FiniteType.PointSeparation

/-!
# Langlands parameters with values in an L-group

Let `K` be a topological field, in practice `ℂ`, and let `G = Spec H` be an affine group over `K`,
in practice the dual group of a reductive group over a local field `F`. Let `W` be a topological
group, in practice the Weil group of `F`, that acts on `G` through a continuous homomorphism
`η : W → Q` to a discrete group and an action `ρ` of `Q` with finite image. Then `Q` can be the
Galois group of a finite extension that splits the reductive group.

Let `S` be another affine group over `K`. A **Langlands parameter** is a continuous homomorphism

`φ : W × S(K) → G(K) ⋊ W`

over `W`, whose values on `W` are semisimple elements of the L-group and whose restriction to `S(K)`
is given by a homomorphism `S → G` of affine groups. The auxiliary group `S` depends on `F`:

* if `F` is nonarchimedean, then `S = SL₂` and `W × S(K)` is the Langlands group `W_F × SL₂(ℂ)`;
* if `F` is archimedean, then `S` is trivial and the Langlands group is `W_F`;
* for the parameters of Arthur, `S` has one more factor `SL₂`.

The first two cases are written out in
`TauCeti/RepresentationTheory/Langlands/Parameter/LanglandsGroup.lean`.

The group `G(K)` acts on parameters by conjugation, and the set `Φ` of equivalence classes is the
set of orbits, `TauCeti.Langlands.ParameterClass`. No condition of relevance to an inner form is
imposed.

These parameters differ from `TauCeti.LParameter`, the L-parameters of Fargues and Scholze. Those
are defined on the Weil group alone, for coefficients that carry no topology, and without a
condition of semisimplicity.

## Main definitions

* `TauCeti.Langlands.Parameter`: Langlands parameters.
* `TauCeti.Langlands.Parameter.algebraicHom`: the homomorphism `S → G` that gives the restriction of
  a parameter to `S(K)`.
* `TauCeti.Langlands.Parameter.ofCommute`: the parameter given by its restrictions to `W` and to
  `S`.
* `TauCeti.Langlands.ParameterClass`: the classes of parameters up to conjugation by `G(K)`.
* `TauCeti.Langlands.Parameter.cocycleEquiv`: parameters as crossed cocycles.
* `TauCeti.Langlands.Parameter.map`: composition with a homomorphism of L-groups.

## Main results

* `TauCeti.Langlands.Parameter.commute`: the restrictions to `W` and to `S(K)` commute.
* `TauCeti.Langlands.Parameter.eq_algebraicHom`: if `K` is algebraically closed and `S` is reduced
  and of finite type, then the homomorphism `S → G` is unique.
* `TauCeti.Langlands.Parameter.cocycle_smul`: conjugation is gauge of crossed cocycles.

## References

* A. Borel, *Automorphic L-functions*, §8.
* B. Gross, M. Reeder, *Arithmetic invariants of discrete Langlands parameters*, §3.2.
* T. Haines, *The stable Bernstein center and test functions for Shimura varieties*, §4.
-/

public section

noncomputable section

open CategoryTheory WithConv SemidirectProduct TauCeti.CommHopfAlgCat

namespace TauCeti.Langlands

universe u

variable {K : Type u} [Field K] [TopologicalSpace K] {H : _root_.CommHopfAlgCat.{u} K}
  {W Q : Type*} [Group W] [TopologicalSpace W] [Group Q] [TopologicalSpace Q]

/-- A **Langlands parameter** with values in the L-group `G(K) ⋊ W` and with auxiliary group `S`: a
continuous homomorphism `W × S(K) → G(K) ⋊ W` over `W` with semisimple values on `W`, whose
restriction to `S(K)` is given by a homomorphism `S → G` of affine groups. For `K = ℂ` and `W` the
Weil group of a local field, these are the L-parameters, with `S = SL₂` over a nonarchimedean field
and `S` trivial over an archimedean one. -/
structure Parameter (ρ : Q →* Aut H) [Finite ρ.range] (η : W →ₜ* Q)
    (S : _root_.CommHopfAlgCat.{u} K) extends
    W × WithConv (S →ₐ[K] K) →ₜ* LGroup (ρ.comp (η : W →* Q)) K where
  /-- The homomorphism lies over `W`. -/
  right_apply' : ∀ x, (toFun x).right = x.1
  /-- The values on `W` are semisimple. -/
  isSemisimple' : ∀ w, LGroup.IsSemisimple (toFun (w, 1))
  /-- The restriction to `S(K)` is algebraic. -/
  exists_algebraic' : ∃ s : H ⟶ S, ∀ g, toFun (1, g) = inl (BialgHom.mapDomain s.hom g)

namespace Parameter

variable {ρ : Q →* Aut H} [Finite ρ.range] {η : W →ₜ* Q} {S : _root_.CommHopfAlgCat.{u} K}

instance : FunLike (Parameter ρ η S) (W × WithConv (S →ₐ[K] K))
    (LGroup (ρ.comp (η : W →* Q)) K) where
  coe φ := φ.toContinuousMonoidHom
  coe_injective φ ψ h := by
    cases φ
    cases ψ
    congr
    exact DFunLike.coe_injective h

instance : ContinuousMapClass (Parameter ρ η S) (W × WithConv (S →ₐ[K] K))
    (LGroup (ρ.comp (η : W →* Q)) K) where
  map_continuous φ := φ.toContinuousMonoidHom.continuous

instance : MonoidHomClass (Parameter ρ η S) (W × WithConv (S →ₐ[K] K))
    (LGroup (ρ.comp (η : W →* Q)) K) where
  map_mul φ := map_mul φ.toContinuousMonoidHom
  map_one φ := map_one φ.toContinuousMonoidHom

/-- A parameter is determined by its values. -/
@[ext]
theorem ext {φ ψ : Parameter ρ η S} (h : ∀ x, φ x = ψ x) : φ = ψ := DFunLike.ext _ _ h

@[simp]
theorem coe_toContinuousMonoidHom (φ : Parameter ρ η S) : ⇑φ.toContinuousMonoidHom = φ := (rfl)

@[simp]
theorem mk_apply (f : W × WithConv (S →ₐ[K] K) →ₜ* LGroup (ρ.comp (η : W →* Q)) K) (h₁ h₂ h₃)
    (x : W × WithConv (S →ₐ[K] K)) : (⟨f, h₁, h₂, h₃⟩ : Parameter ρ η S) x = f x := (rfl)

variable (φ : Parameter ρ η S)

/-- A parameter lies over `W`. -/
@[simp]
theorem right_apply (x : W × WithConv (S →ₐ[K] K)) : (φ x).right = x.1 := φ.right_apply' x

/-- The values of a parameter on `W` are semisimple. -/
theorem isSemisimple (w : W) : LGroup.IsSemisimple (φ (w, 1)) := φ.isSemisimple' w

/-! ### The restrictions to the two factors -/

/-- A homomorphism `S → G` of affine groups, given by a map of coordinate rings, that induces the
restriction of the parameter to `S(K)`. It is unique in the usual cases, by
`TauCeti.Langlands.Parameter.eq_algebraicHom`. -/
def algebraicHom : H ⟶ S := φ.exists_algebraic'.choose

/-- The restriction of a parameter to `S(K)` is induced by `φ.algebraicHom`. -/
theorem apply_one_left (g : WithConv (S →ₐ[K] K)) :
    φ (1, g) = inl (BialgHom.mapDomain φ.algebraicHom.hom g) :=
  φ.exists_algebraic'.choose_spec g

/-- **The restrictions of a parameter to `W` and to `S(K)` commute.** -/
theorem commute (w : W) (g : WithConv (S →ₐ[K] K)) : Commute (φ (w, 1)) (φ (1, g)) :=
  (MonoidHom.commute_inl_inr w g).map φ

/-- A parameter is the product of its restrictions to `W` and to `S(K)`. -/
theorem apply_eq_mul (x : W × WithConv (S →ₐ[K] K)) :
    φ x = φ (x.1, 1) * inl (BialgHom.mapDomain φ.algebraicHom.hom x.2) := by
  rw [← apply_one_left, ← map_mul, Prod.mk_mul_mk, mul_one, one_mul]

/-- Two parameters with the same restriction to `W` and the same homomorphism `S → G` are equal. -/
theorem ext_of_algebraicHom {φ ψ : Parameter ρ η S} (h : ∀ w, φ (w, 1) = ψ (w, 1))
    (h' : φ.algebraicHom = ψ.algebraicHom) : φ = ψ :=
  ext fun x ↦ by rw [apply_eq_mul, h, h', ← apply_eq_mul]

/-- **Uniqueness of the homomorphism `S → G`.** If `K` is algebraically closed and `S` is reduced
and of finite type, as `SL₂` is, then the restriction of a parameter to `S(K)` determines the
homomorphism of affine groups that induces it. -/
theorem eq_algebraicHom [IsAlgClosed K] [Algebra.FiniteType K S] [IsReduced S] {s : H ⟶ S}
    (h : ∀ g, φ (1, g) = inl (BialgHom.mapDomain s.hom g)) : s = φ.algebraicHom := by
  refine ConcreteCategory.hom_ext _ _ fun x ↦
    eq_of_forall_algHom_apply_eq (k := K) (K := K) fun f ↦ ?_
  have hf := inl_injective ((h (toConv f)).symm.trans (φ.apply_one_left (toConv f)))
  simpa only [BialgHom.mapDomain_apply_apply, ofConv_toConv] using congr(($hf).ofConv x)

section Topological

variable [DiscreteTopology Q] [IsTopologicalGroup W] [IsTopologicalSemiring K]

/-- The parameter `(w, g) ↦ r w * s g` given by a continuous homomorphism `r : W → G(K) ⋊ W` over
`W` with semisimple values and a homomorphism `s : S → G` of affine groups whose values on
`K`-points commute with those of `r`. -/
def ofCommute (r : W →ₜ* LGroup (ρ.comp (η : W →* Q)) K) (hr : ∀ w, (r w).right = w)
    (hs : ∀ w, LGroup.IsSemisimple (r w)) (s : H ⟶ S)
    (hc : ∀ w g, Commute (r w) (inl (BialgHom.mapDomain s.hom g))) : Parameter ρ η S where
  toFun x := r x.1 * inl (BialgHom.mapDomain s.hom x.2)
  map_one' := by rw [Prod.fst_one, Prod.snd_one, map_one, map_one, map_one, mul_one]
  map_mul' x y := by
    rw [Prod.fst_mul, Prod.snd_mul, map_mul, map_mul, map_mul]
    exact (hc y.1 x.2).mul_mul_mul_comm _ _
  continuous_toFun := (r.continuous.comp continuous_fst).mul
    (continuous_inl.comp ((BialgHom.continuous_mapDomain _).comp continuous_snd))
  right_apply' x := by simp [hr]
  isSemisimple' w := by simpa only [map_one, mul_one] using hs w
  exists_algebraic' := ⟨s, fun g ↦ by rw [map_one, one_mul]⟩

variable {r : W →ₜ* LGroup (ρ.comp (η : W →* Q)) K} (hr : ∀ w, (r w).right = w)
  (hs : ∀ w, LGroup.IsSemisimple (r w)) {s : H ⟶ S}
  (hc : ∀ w g, Commute (r w) (inl (BialgHom.mapDomain s.hom g)))

theorem ofCommute_apply (x : W × WithConv (S →ₐ[K] K)) :
    ofCommute r hr hs s hc x = r x.1 * inl (BialgHom.mapDomain s.hom x.2) := (rfl)

@[simp]
theorem ofCommute_apply_one_right (w : W) : ofCommute r hr hs s hc (w, 1) = r w := by
  rw [ofCommute_apply, map_one, map_one, mul_one]

/-- In the usual cases `ofCommute` recovers the homomorphism `S → G` from which it is built. -/
@[simp]
theorem algebraicHom_ofCommute [IsAlgClosed K] [Algebra.FiniteType K S] [IsReduced S] :
    (ofCommute r hr hs s hc).algebraicHom = s :=
  ((ofCommute r hr hs s hc).eq_algebraicHom fun g ↦ by
    rw [ofCommute_apply, map_one, one_mul]).symm

/-! ### Conjugation -/

/-- Conjugation of a parameter by a point of `G`. -/
instance : SMul (WithConv (H →ₐ[K] K)) (Parameter ρ η S) where
  smul h φ :=
    { toFun x := inl h * φ x * (inl h)⁻¹
      map_one' := by simp
      map_mul' x y := by simp [mul_assoc]
      continuous_toFun := (continuous_const.mul (map_continuous φ)).mul continuous_const
      right_apply' x := by simp
      isSemisimple' w := (LGroup.isSemisimple_conj_iff _ _).mpr (φ.isSemisimple w)
      exists_algebraic' := by
        -- `HopfAlgebra.points` at `CommAlgCat.of K K` is the group `G(K)` by definition. The action
        -- on homomorphisms `S → G` and its evaluation are stated for that spelling.
        refine ⟨(show HopfAlgebra.points (CommAlgCat.of K K) from h) • φ.algebraicHom, fun g ↦ ?_⟩
        have hg := _root_.CommHopfAlgCat.Hom.mapDomain_smul_apply φ.algebraicHom h
          (CommAlgCat.of K K) g
        rw [HopfAlgebra.extendPoint_self] at hg
        rw [apply_one_left, ← map_inv, ← map_mul, ← map_mul]
        exact congrArg inl hg.symm }

/-- Conjugation of a parameter by `h` conjugates its values by `(h, 1)`. -/
@[simp]
theorem smul_apply (h : WithConv (H →ₐ[K] K)) (φ : Parameter ρ η S)
    (x : W × WithConv (S →ₐ[K] K)) : (h • φ) x = inl h * φ x * (inl h)⁻¹ := (rfl)

/-- The action of `G(K)` on parameters by conjugation. -/
instance : MulAction (WithConv (H →ₐ[K] K)) (Parameter ρ η S) where
  one_smul φ := ext fun x ↦ by simp
  mul_smul g h φ := ext fun x ↦ by simp [mul_assoc]

end Topological

/-! ### Crossed cocycles -/

/-- The `G(K)`-coordinate of a parameter, as a crossed cocycle of `W × S(K)`, which acts on `G(K)`
through `W`. -/
def cocycle : CrossedCocycle ((pointsAction (ρ.comp (η : W →* Q)) K).comp
    (MonoidHom.fst W (WithConv (S →ₐ[K] K)))) :=
  .ofSemidirectHom (φ : _ →* _) <| MonoidHom.ext fun x ↦ by simp

@[simp]
theorem cocycle_apply (x : W × WithConv (S →ₐ[K] K)) : φ.cocycle x = (φ x).left :=
  CrossedCocycle.ofSemidirectHom_apply _ _ _

/-- **Parameters as crossed cocycles.** The `G(K)`-coordinate identifies Langlands parameters with
the continuous crossed cocycles `c : W × S(K) → G(K)` such that `(c w, w)` is semisimple for all `w`
in `W` and the restriction of `c` to `S(K)` is given by a homomorphism `S → G`. -/
def cocycleEquiv : Parameter ρ η S ≃
    {c : CrossedCocycle ((pointsAction (ρ.comp (η : W →* Q)) K).comp
        (MonoidHom.fst W (WithConv (S →ₐ[K] K)))) //
      Continuous c ∧ (∀ w, LGroup.IsSemisimple
        (⟨c (w, 1), w⟩ : LGroup (ρ.comp (η : W →* Q)) K)) ∧
      ∃ s : H ⟶ S, ∀ g, c (1, g) = BialgHom.mapDomain s.hom g} where
  toFun φ := ⟨φ.cocycle,
    (continuous_left.comp (map_continuous φ)).congr fun x ↦ (φ.cocycle_apply x).symm,
    fun w ↦ by
      convert φ.isSemisimple w
      exacts [φ.cocycle_apply _, (φ.right_apply (w, 1)).symm],
    φ.algebraicHom, fun g ↦ by rw [cocycle_apply, apply_one_left, left_inl]⟩
  invFun c :=
    { toFun x := ⟨c.val x, x.1⟩
      map_one' := SemidirectProduct.ext c.val.apply_one rfl
      map_mul' x y := SemidirectProduct.ext (c.val.apply_mul x y) rfl
      continuous_toFun := c.property.1.semidirectProduct_mk continuous_fst
      right_apply' _ := rfl
      isSemisimple' := c.property.2.1
      exists_algebraic' := c.property.2.2.imp fun s hs g ↦
        SemidirectProduct.ext ((hs g).trans (left_inl _).symm) (right_inl _).symm }
  left_inv φ := ext fun x ↦ by
    apply SemidirectProduct.ext
    exacts [φ.cocycle_apply x, (φ.right_apply x).symm]
  right_inv c := Subtype.ext <| CrossedCocycle.ext fun x ↦ cocycle_apply _ x

@[simp]
theorem coe_cocycleEquiv_apply : (cocycleEquiv φ).val = φ.cocycle := (rfl)

/-- Conjugation of parameters is gauge of crossed cocycles. -/
@[simp]
theorem cocycle_smul [DiscreteTopology Q] [IsTopologicalGroup W] [IsTopologicalSemiring K]
    (h : WithConv (H →ₐ[K] K)) : (h • φ).cocycle = h • φ.cocycle :=
  CrossedCocycle.ext fun x ↦ by simp [mul_assoc]

/-! ### Homomorphisms of L-groups -/

section Map

variable [CharZero K] {H' : _root_.CommHopfAlgCat.{u} K} {Q' : Type*} [Group Q']
  [TopologicalSpace Q'] {ρ' : Q' →* Aut H'} [Finite ρ'.range] {η' : W →ₜ* Q'} (f : H' ⟶ H)
  (hf : ∀ w, (ρ' (η' w)).asIso.hom ≫ f = f ≫ (ρ (η w)).asIso.hom)

/-- **Functoriality in the L-group.** In characteristic zero, the composite of a parameter with the
homomorphism `G(K) ⋊ W → G'(K) ⋊ W` induced by a `W`-equivariant homomorphism `G → G'` of affine
groups is a parameter. -/
def map : Parameter ρ' η' S where
  toFun x := LGroup.map (σ := ρ.comp (η : W →* Q)) (σ' := ρ'.comp (η' : W →* Q')) f (.id W) hf K
    (φ x)
  map_one' := by rw [map_one, map_one]
  map_mul' x y := by rw [map_mul, map_mul]
  continuous_toFun := (LGroup.continuous_map f (.id W) hf K continuous_id).comp (map_continuous φ)
  right_apply' x := by simp
  isSemisimple' w := (φ.isSemisimple w).map (f := .id W) hf
    ((ρ.comp (η : W →* Q)).range.natCast_orderOf_ne_zero ⟨_, rfl⟩
      (Nat.cast_ne_zero.mpr Nat.card_pos.ne'))
    ((ρ'.comp (η' : W →* Q')).range.natCast_orderOf_ne_zero ⟨_, rfl⟩
      (Nat.cast_ne_zero.mpr Nat.card_pos.ne'))
  exists_algebraic' := ⟨f ≫ φ.algebraicHom, fun g ↦ by
    rw [apply_one_left, LGroup.map_inl, _root_.CommHopfAlgCat.hom_comp, BialgHom.mapDomain_comp,
      MonoidHom.comp_apply]⟩

@[simp]
theorem map_apply (x : W × WithConv (S →ₐ[K] K)) :
    φ.map f hf x = LGroup.map (σ := ρ.comp (η : W →* Q)) (σ' := ρ'.comp (η' : W →* Q')) f (.id W)
      hf K (φ x) := (rfl)

/-- Composition with a homomorphism of L-groups is compatible with conjugation. -/
@[simp]
theorem map_smul [DiscreteTopology Q] [DiscreteTopology Q'] [IsTopologicalGroup W]
    [IsTopologicalSemiring K] (h : WithConv (H →ₐ[K] K)) :
    (h • φ).map f hf = BialgHom.mapDomain f.hom h • φ.map f hf :=
  ext fun x ↦ by simp [-BialgHom.mapDomain_apply]

end Map

end Parameter

section ParameterClass

variable [DiscreteTopology Q] [IsTopologicalGroup W] [IsTopologicalSemiring K]

/-- The set `Φ` of **classes of Langlands parameters** up to conjugation by `G(K)`. -/
abbrev ParameterClass (ρ : Q →* Aut H) [Finite ρ.range] (η : W →ₜ* Q)
    (S : _root_.CommHopfAlgCat.{u} K) : Type _ :=
  MulAction.orbitRel.Quotient (WithConv (H →ₐ[K] K)) (Parameter ρ η S)

end ParameterClass

end TauCeti.Langlands
