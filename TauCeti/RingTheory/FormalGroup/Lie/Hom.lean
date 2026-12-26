/-
Copyright (c) 2026 Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.FormalGroup.Lie.AddInv

/-!
# Homomorphisms of formal Lie groups

A `FormalLieGroup.Hom` is an origin-preserving tuple of series compatible with the
laws of two `FormalLieGroup`s. The coordinate variables give `FormalLieGroup.Hom.id`,
and `MvPowerSeries.subst` gives `FormalLieGroup.Hom.comp`. Use `FormalLieGroup.Hom.ext`
to compare maps coordinatewise. Contravariantly, `f : F → G` induces the algebra map
`FormalLieGroup.Hom.pullback f` between coordinate rings, `φ ↦ φ(f(X))`, which reverses
composition (`FormalLieGroup.Hom.pullback_comp`); along an isomorphism it is an algebra
isomorphism (`FormalLieGroup.Hom.pullbackEquiv`). `FormalLieGroup.Hom.instAddCommMonoid` uses
substitution into the codomain law for pointwise addition and the all-zero tuple for zero.
Composition preserves both in each argument, as shown by `FormalLieGroup.Hom.add_comp`,
`FormalLieGroup.Hom.comp_add`, `FormalLieGroup.Hom.zero_comp`, and
`FormalLieGroup.Hom.comp_zero`. Substitution into the formal inverse
`FormalLieGroup.addInvX` of the codomain negates homomorphisms, and
`FormalLieGroup.Hom.instAddCommGroup` makes `Hom F G` an additive commutative group;
composition commutes with negation in each argument (`FormalLieGroup.Hom.neg_comp`,
`FormalLieGroup.Hom.comp_neg`).

## References

* J. Stix, *A course on finite flat group schemes and p-divisible groups* (2012), §10.2.2.
-/

public section

open MvPowerSeries

namespace TauCeti.FormalLieGroup

variable {R : Type*} [CommRing R]

/-- A homomorphism of formal Lie groups over `R` is a tuple of series with zero
constant term satisfying `f(F(X, Y)) = G(f(X), f(Y))` coordinatewise. -/
structure Hom (F G : FormalLieGroup R) where
  /-- One series in the source variables for each target coordinate. -/
  toPowerSeries : Fin G.dimension → MvPowerSeries (Fin F.dimension) R
  /-- Each coordinate of the map sends the origin to zero. -/
  constantCoeff_eq_zero (i : Fin G.dimension) : (toPowerSeries i).constantCoeff = 0
  /-- The coordinate equation `f(F(X, Y)) = G(f(X), f(Y))`. -/
  map_law (i : Fin G.dimension) :
    (toPowerSeries i).subst F.law =
      (G.law i).subst
        (Sum.elim (fun j ↦ rename Sum.inl (toPowerSeries j))
          (fun j ↦ rename Sum.inr (toPowerSeries j)))

namespace Hom

variable {F G H : FormalLieGroup R}

/-- Two homomorphisms are equal if they agree in each coordinate series. -/
@[ext]
theorem ext {f g : Hom F G} (h : ∀ i, f.toPowerSeries i = g.toPowerSeries i) : f = g := by
  cases f
  cases g
  cases funext h
  rfl

/-- The coordinate family of a homomorphism admits formal substitution. -/
theorem hasSubst (f : Hom F G) : HasSubst f.toPowerSeries :=
  hasSubst_of_constantCoeff_zero f.constantCoeff_eq_zero

/-- The renamed copies of a homomorphism coordinate family admit substitution. -/
theorem hasSubst_sumElim_rename (f : Hom F G) :
    HasSubst (Sum.elim (fun j ↦ rename Sum.inl (f.toPowerSeries j))
      (fun j ↦ rename Sum.inr (f.toPowerSeries j))) :=
  (f.hasSubst.rename Sum.inl).sumElim (f.hasSubst.rename Sum.inr)

/-- The homomorphism equation after substituting an admissible family `a`
for both blocks of source variables. -/
theorem map_law_subst (f : Hom F G) {σ : Type*}
    {a : Fin F.dimension ⊕ Fin F.dimension → MvPowerSeries σ R} (ha : HasSubst a)
    (i : Fin G.dimension) :
    (f.toPowerSeries i).subst (fun j ↦ (F.law j).subst a) =
      (G.law i).subst (Sum.elim (fun j ↦ (f.toPowerSeries j).subst (a ∘ Sum.inl))
        (fun j ↦ (f.toPowerSeries j).subst (a ∘ Sum.inr))) := by
  let b := Sum.elim (fun j ↦ rename Sum.inl (f.toPowerSeries j))
    (fun j ↦ rename Sum.inr (f.toPowerSeries j))
  have hb : HasSubst b := f.hasSubst_sumElim_rename
  have hright : (fun j ↦ subst a (b j)) =
      Sum.elim (fun j ↦ (f.toPowerSeries j).subst (a ∘ Sum.inl))
        (fun j ↦ (f.toPowerSeries j).subst (a ∘ Sum.inr)) := by
    simp only [b, ← Function.comp_def (subst a), Sum.comp_elim]
    simp only [Function.comp_def (subst a), subst_rename _ _ ha]
  have h : ((f.toPowerSeries i).subst F.law).subst a = ((G.law i).subst b).subst a :=
    congrArg (subst a) (f.map_law i)
  simpa only [subst_comp_subst_apply F.hasSubst_law ha, subst_comp_subst_apply hb ha, hright]
    using h

/-- The identity on `F` has the corresponding variable as each coordinate series. -/
noncomputable def id (F : FormalLieGroup R) : Hom F F where
  toPowerSeries := X
  constantCoeff_eq_zero := constantCoeff_X
  map_law i := by
    have hX :
        Sum.elim (fun j ↦ rename Sum.inl (X (R := R) j))
          (fun j ↦ rename Sum.inr (X j)) = (X : _ → MvPowerSeries
            (Fin F.dimension ⊕ Fin F.dimension) R) := by
      simpa only [rename_X, Function.comp_def] using
        (Sum.elim_comp_inl_inr (X : Fin F.dimension ⊕ Fin F.dimension → _))
    rw [subst_X F.hasSubst_law, hX, subst_self, Function.id_def]

/-- The coordinate series of `Hom.id` is the corresponding variable. -/
@[simp]
theorem id_toPowerSeries (F : FormalLieGroup R) :
    (id F).toPowerSeries = X := by rfl

/-- Composition `g.comp f` substitutes the series of `f` into each coordinate of `g`. -/
noncomputable def comp (g : Hom G H) (f : Hom F G) : Hom F H where
  toPowerSeries i := (g.toPowerSeries i).subst f.toPowerSeries
  constantCoeff_eq_zero i :=
    constantCoeff_subst_eq_zero f.hasSubst f.constantCoeff_eq_zero (g.constantCoeff_eq_zero i)
  map_law i := by
    let a := Sum.elim (fun j ↦ rename Sum.inl (f.toPowerSeries j))
      (fun j ↦ rename Sum.inr (f.toPowerSeries j))
    have ha : HasSubst a := f.hasSubst_sumElim_rename
    rw [subst_comp_subst_apply f.hasSubst F.hasSubst_law]
    simp_rw [f.map_law]
    simpa only [a, Sum.elim_comp_inl, Sum.elim_comp_inr, rename_subst _ _ f.hasSubst]
      using g.map_law_subst ha i

/-- The coordinate series of `g.comp f` is obtained by substitution. -/
@[simp]
theorem comp_toPowerSeries (g : Hom G H) (f : Hom F G) :
    (g.comp f).toPowerSeries = fun i ↦ (g.toPowerSeries i).subst f.toPowerSeries := by rfl

/-- Composing with the identity on the target leaves a homomorphism unchanged. -/
@[simp]
theorem id_comp (f : Hom F G) : (id G).comp f = f := by
  apply ext
  intro i
  simp only [comp_toPowerSeries, id_toPowerSeries, subst_X f.hasSubst]

/-- Composing with the identity on the source leaves a homomorphism unchanged. -/
@[simp]
theorem comp_id (f : Hom F G) : f.comp (id F) = f := by
  apply ext
  intro i
  simp only [comp_toPowerSeries, id_toPowerSeries, subst_self, id_eq]

/-- Composition of formal Lie group homomorphisms is associative. -/
theorem comp_assoc {K : FormalLieGroup R} (h : Hom H K) (g : Hom G H)
    (f : Hom F G) : (h.comp g).comp f = h.comp (g.comp f) := by
  apply ext
  intro i
  simp only [comp_toPowerSeries]
  exact subst_comp_subst_apply g.hasSubst f.hasSubst (h.toPowerSeries i)

/-- The pullback `f^*` of power series along a homomorphism `f : F → G`: the algebra map from
the coordinate ring of `G` to that of `F` substituting the coordinate series of `f` for the
variables of `G`. -/
noncomputable def pullback (f : Hom F G) :
    MvPowerSeries (Fin G.dimension) R →ₐ[R] MvPowerSeries (Fin F.dimension) R :=
  substAlgHom f.hasSubst

/-- The pullback of a series along `f` is its substitution at the coordinate series of `f`. -/
theorem pullback_apply (f : Hom F G) (φ : MvPowerSeries (Fin G.dimension) R) :
    f.pullback φ = φ.subst f.toPowerSeries :=
  substAlgHom_apply f.hasSubst φ

/-- The pullback along `f` sends the `i`-th variable to the `i`-th coordinate series of `f`. -/
@[simp]
theorem pullback_X (f : Hom F G) (i : Fin G.dimension) : f.pullback (X i) = f.toPowerSeries i :=
  substAlgHom_X f.hasSubst i

/-- The pullback of the identity is the identity. -/
@[simp]
theorem pullback_id (F : FormalLieGroup R) : (id F).pullback = AlgHom.id R _ := by
  ext φ : 1
  simp [pullback_apply, subst_self]

/-- The pullback along a composite is the composite of the pullbacks, in the opposite order. -/
@[simp]
theorem pullback_comp (g : Hom G H) (f : Hom F G) :
    (g.comp f).pullback = f.pullback.comp g.pullback := by
  ext φ : 1
  simp only [pullback_apply, comp_toPowerSeries, AlgHom.coe_comp, Function.comp_apply]
  exact (subst_comp_subst_apply g.hasSubst f.hasSubst φ).symm

/-- The pullback along an isomorphism `f : F → G` of formal Lie groups with inverse `g` is an
algebra isomorphism from the coordinate ring of `G` to that of `F`, with inverse `g^*`. -/
noncomputable def pullbackEquiv (f : Hom F G) (g : Hom G F) (hgf : g.comp f = id F)
    (hfg : f.comp g = id G) :
    MvPowerSeries (Fin G.dimension) R ≃ₐ[R] MvPowerSeries (Fin F.dimension) R :=
  .ofAlgHom f.pullback g.pullback (by rw [← pullback_comp, hgf, pullback_id])
    (by rw [← pullback_comp, hfg, pullback_id])

/-- The isomorphism `pullbackEquiv f g hgf hfg` is the pullback along `f`. -/
@[simp]
theorem pullbackEquiv_apply (f : Hom F G) (g : Hom G F) (hgf : g.comp f = id F)
    (hfg : f.comp g = id G) (φ : MvPowerSeries (Fin G.dimension) R) :
    pullbackEquiv f g hgf hfg φ = f.pullback φ := by
  rw [pullbackEquiv, AlgEquiv.ofAlgHom_apply]

/-- The inverse of `pullbackEquiv f g hgf hfg` is the pullback along `g`. -/
@[simp]
theorem pullbackEquiv_symm_apply (f : Hom F G) (g : Hom G F) (hgf : g.comp f = id F)
    (hfg : f.comp g = id G) (φ : MvPowerSeries (Fin F.dimension) R) :
    (pullbackEquiv f g hgf hfg).symm φ = g.pullback φ := by
  rw [pullbackEquiv, AlgEquiv.ofAlgHom_symm_apply]

/-- The pullback along an isomorphism of formal Lie groups is bijective. -/
theorem bijective_pullback (f : Hom F G) (g : Hom G F) (hgf : g.comp f = id F)
    (hfg : f.comp g = id G) : Function.Bijective f.pullback :=
  funext (pullbackEquiv_apply f g hgf hfg) ▸ (pullbackEquiv f g hgf hfg).bijective

/-- The homomorphism from `F` to `G` that is zero in every coordinate. -/
noncomputable instance : Zero (Hom F G) where
  zero := {
    toPowerSeries _ := 0
    constantCoeff_eq_zero _ := map_zero constantCoeff
    map_law i := by
      simp only [← coe_substAlgHom F.hasSubst_law, map_zero, ← Pi.zero_def]
      exact (G.law_zero_left' HasSubst.zero i).symm
  }

/-- The pointwise sum of `f` and `g` under the codomain law. -/
noncomputable instance : Add (Hom F G) where
  add f g :=
    let inputs := Sum.elim f.toPowerSeries g.toPowerSeries
    have hsubst : HasSubst inputs := f.hasSubst.sumElim g.hasSubst
    { toPowerSeries i := (G.law i).subst inputs
      constantCoeff_eq_zero i := by
        apply constantCoeff_subst_eq_zero hsubst _ (G.constantCoeff_law i)
        intro j
        cases j with
        | inl j => exact f.constantCoeff_eq_zero j
        | inr j => exact g.constantCoeff_eq_zero j
      map_law i := by
        have hfamily :
            (fun j ↦ subst F.law (inputs j)) =
              Sum.elim (fun j ↦ (f.toPowerSeries j).subst F.law)
                (fun j ↦ (g.toPowerSeries j).subst F.law) :=
          Sum.comp_elim (subst F.law) f.toPowerSeries g.toPowerSeries
        have hrename (e : Fin F.dimension → Fin F.dimension ⊕ Fin F.dimension)
            (j : Fin G.dimension) :
            rename e ((G.law j).subst inputs) =
              (G.law j).subst (Sum.elim (fun a ↦ rename e (f.toPowerSeries a))
                (fun a ↦ rename e (g.toPowerSeries a))) := by
          rw [rename_subst e _ hsubst]
          exact congrArg (subst · (G.law j))
            (Sum.comp_elim (rename e) f.toPowerSeries g.toPowerSeries)
        rw [subst_comp_subst_apply hsubst F.hasSubst_law, hfamily]
        simp only [f.map_law, g.map_law, hrename]
        exact G.law_law_law_comm' (f.hasSubst.rename Sum.inl) (f.hasSubst.rename Sum.inr)
          (g.hasSubst.rename Sum.inl) (g.hasSubst.rename Sum.inr) i }

/-- Every coordinate of the zero homomorphism is the zero series. -/
@[simp]
theorem toPowerSeries_zero : (0 : Hom F G).toPowerSeries = fun _ ↦ 0 :=
  by rfl

/-- The pullback along the zero homomorphism sends a series to its constant coefficient. -/
@[simp]
theorem pullback_zero (φ : MvPowerSeries (Fin G.dimension) R) :
    (0 : Hom F G).pullback φ = algebraMap R _ (constantCoeff φ) := by
  rw [pullback_apply, toPowerSeries_zero, ← Pi.zero_def, subst_zero_eq_C_constantCoeff]
  simp [algebraMap_apply]

/-- The coordinates of a sum are obtained by substituting the two maps into the codomain law. -/
@[simp]
theorem toPowerSeries_add (f g : Hom F G) :
    (f + g).toPowerSeries =
      fun i ↦ (G.law i).subst (Sum.elim f.toPowerSeries g.toPowerSeries) :=
  by rfl

/-- The codomain law makes `Hom F G` an additive monoid under pointwise addition. -/
noncomputable instance instAddCommMonoid : AddCommMonoid (Hom F G) where
  add_assoc f g h := ext fun i ↦ by
    simpa only [toPowerSeries_add] using G.law_assoc' f.hasSubst g.hasSubst h.hasSubst i
  zero_add f := ext fun i ↦ by
    simpa only [toPowerSeries_add, toPowerSeries_zero] using G.law_zero_left' f.hasSubst i
  add_zero f := ext fun i ↦ by
    simpa only [toPowerSeries_add, toPowerSeries_zero] using G.law_zero_right' f.hasSubst i
  add_comm f g := ext fun i ↦ by
    simpa only [toPowerSeries_add] using G.law_comm' g.hasSubst f.hasSubst i
  nsmul := nsmulRec

/-- Composition with the zero homomorphism on the target is zero. -/
@[simp]
theorem zero_comp {F G H : FormalLieGroup R} (f : Hom F G) : (0 : Hom G H).comp f = 0 := by
  apply ext
  intro i
  simp only [comp_toPowerSeries, toPowerSeries_zero, ← coe_substAlgHom f.hasSubst, map_zero]

/-- Composition distributes over addition in its outer homomorphism. -/
theorem add_comp {F G H : FormalLieGroup R} (g₁ g₂ : Hom G H) (f : Hom F G) :
    (g₁ + g₂).comp f = g₁.comp f + g₂.comp f := by
  apply ext
  intro i
  simp only [comp_toPowerSeries, toPowerSeries_add]
  rw [subst_comp_subst_apply (g₁.hasSubst.sumElim g₂.hasSubst) f.hasSubst]
  exact congrArg (subst · (H.law i))
    (Sum.comp_elim (subst f.toPowerSeries) g₁.toPowerSeries g₂.toPowerSeries)

/-- Composition distributes over addition in its inner homomorphism. -/
theorem comp_add {F G H : FormalLieGroup R} (h : Hom G H) (f₁ f₂ : Hom F G) :
    h.comp (f₁ + f₂) = h.comp f₁ + h.comp f₂ := by
  apply ext
  intro i
  simp only [comp_toPowerSeries, toPowerSeries_add]
  let a := Sum.elim f₁.toPowerSeries f₂.toPowerSeries
  have ha : HasSubst a := f₁.hasSubst.sumElim f₂.hasSubst
  simpa only [a, Function.comp_def, Sum.elim_inl, Sum.elim_inr,
    comp_toPowerSeries, toPowerSeries_add] using
    h.map_law_subst ha i

/-- Composition with the zero homomorphism on the source is zero. -/
@[simp]
theorem comp_zero {F G H : FormalLieGroup R} (h : Hom G H) : h.comp (0 : Hom F G) = 0 := by
  apply ext
  intro i
  simp only [comp_toPowerSeries, toPowerSeries_zero, ← Pi.zero_def]
  exact subst_zero_of_constantCoeff_zero (h.constantCoeff_eq_zero i)

/-- The negation of `f`, obtained by substituting `f` into the formal inverse of the codomain.
It is a homomorphism because the formal inverse is additive
(`FormalLieGroup.subst_addInvX_law_subst`). -/
noncomputable instance : Neg (Hom F G) where
  neg f := {
    toPowerSeries i := (G.addInvX i).subst f.toPowerSeries
    constantCoeff_eq_zero i :=
      constantCoeff_subst_eq_zero f.hasSubst f.constantCoeff_eq_zero (G.constantCoeff_addInvX i)
    map_law i := by
      rw [subst_comp_subst_apply f.hasSubst F.hasSubst_law]
      simp only [f.map_law]
      rw [G.subst_addInvX_law_subst (f.hasSubst.rename Sum.inl) (f.hasSubst.rename Sum.inr)]
      simp only [rename_subst _ _ f.hasSubst] }

/-- The coordinates of `-f` are obtained by substituting `f` into the formal inverse. -/
@[simp]
theorem toPowerSeries_neg (f : Hom F G) :
    (-f).toPowerSeries = fun i ↦ (G.addInvX i).subst f.toPowerSeries :=
  by rfl

/-- The coordinates of the negated identity are the formal inverse. -/
theorem toPowerSeries_neg_id (F : FormalLieGroup R) : (-id F).toPowerSeries = F.addInvX := by
  simp only [toPowerSeries_neg, id_toPowerSeries, subst_self, id_eq]

/-- The codomain law and its formal inverse make `Hom F G` an additive commutative group. -/
noncomputable instance instAddCommGroup : AddCommGroup (Hom F G) where
  __ := instAddCommMonoid
  neg_add_cancel f := ext fun i ↦ by
    simpa only [toPowerSeries_add, toPowerSeries_neg, toPowerSeries_zero] using
      G.subst_addInvX_self_eq_zero f.hasSubst i
  zsmul := zsmulRec

/-- The coordinates of `f - g` substitute `f` and the negation of `g` into the codomain law. -/
@[simp]
theorem toPowerSeries_sub (f g : Hom F G) :
    (f - g).toPowerSeries = fun i ↦
      (G.law i).subst (Sum.elim f.toPowerSeries fun j ↦ (G.addInvX j).subst g.toPowerSeries) := by
  rw [sub_eq_add_neg, toPowerSeries_add, toPowerSeries_neg]

/-- Composition commutes with negation of its outer homomorphism. -/
@[simp]
theorem neg_comp (g : Hom G H) (f : Hom F G) : (-g).comp f = -g.comp f :=
  eq_neg_of_add_eq_zero_left (by rw [← add_comp, neg_add_cancel, zero_comp])

/-- Composition commutes with negation of its inner homomorphism. -/
@[simp]
theorem comp_neg (h : Hom G H) (f : Hom F G) : h.comp (-f) = -h.comp f :=
  eq_neg_of_add_eq_zero_left (by rw [← comp_add, neg_add_cancel, comp_zero])

/-- Composition distributes over subtraction in its outer homomorphism. -/
theorem sub_comp (g₁ g₂ : Hom G H) (f : Hom F G) :
    (g₁ - g₂).comp f = g₁.comp f - g₂.comp f := by
  rw [sub_eq_add_neg, add_comp, neg_comp, ← sub_eq_add_neg]

/-- Composition distributes over subtraction in its inner homomorphism. -/
theorem comp_sub (h : Hom G H) (f₁ f₂ : Hom F G) :
    h.comp (f₁ - f₂) = h.comp f₁ - h.comp f₂ := by
  rw [sub_eq_add_neg, comp_add, comp_neg, ← sub_eq_add_neg]

end Hom

end TauCeti.FormalLieGroup
