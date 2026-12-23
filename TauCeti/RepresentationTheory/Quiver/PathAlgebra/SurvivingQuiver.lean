/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RepresentationTheory.Quiver.PathAlgebra.Monomial.Basic
import TauCeti.Combinatorics.Quiver.Prefunctor

/-!
# Removing zero vertices and arrows from a quiver presentation

A relation of length zero or one can erase a vertex or an arrow. Keeping just the
surviving generators gives a new path algebra mapping onto the original quotient.
The inclusion of paths need not preserve the unit before passing to the quotient.
-/

public section

namespace TauCeti.PathAlgebra

universe u v w

variable {k : Type w} [CommRing k] {Q : Type u} [Quiver.{v} Q] [Finite Q]

/-- The subquiver consisting of the vertices and arrows outside the ideal of relations. -/
@[expose] def SurvivingQuiver (I : Ideal (pathAlgebra k Q)) :=
  {i : Q // vertexIdempotent k i ∉ I}

namespace SurvivingQuiver

variable (I : Ideal (pathAlgebra k Q))

instance : Finite (SurvivingQuiver I) := by
  unfold SurvivingQuiver
  infer_instance

instance : Quiver.{v} (SurvivingQuiver I) where
  Hom i j := {a : Subtype.val i ⟶ Subtype.val j // (ofArrow a : pathAlgebra k Q) ∉ I}

/-- Forget the survival proofs on the vertices and arrows. -/
@[expose] def inclusion : SurvivingQuiver I ⥤q Q where
  obj i := Subtype.val i
  map a := Subtype.val a

/-- View a path of the smaller quiver as a path of the original quiver. -/
@[expose] def forget (p : Quiver.TotalPath (SurvivingQuiver I)) : Quiver.TotalPath Q :=
  ⟨Subtype.val p.1, Subtype.val p.2.1, (inclusion I).mapPath p.2.2⟩

private theorem mapPath_injective {i j : SurvivingQuiver I} (p : _root_.Quiver.Path i j) :
    ∀ q : _root_.Quiver.Path i j, (inclusion I).mapPath p = (inclusion I).mapPath q → p = q := by
  induction p with
  | nil =>
    intro q h
    cases q with
    | nil => rfl
    | cons => cases h
  | @cons j l p a ih =>
    intro q h
    cases q with
    | nil => cases h
    | @cons j' _ q b =>
      rw [Prefunctor.mapPath_cons, Prefunctor.mapPath_cons] at h
      obtain ⟨he, hp, ha⟩ := _root_.Quiver.Path.cons.inj h
      have hj : j = j' := Subtype.ext he
      subst j'
      rw [ih q (eq_of_heq hp), show a = b from Subtype.ext (eq_of_heq ha)]

/-- Forgetting survival proofs never identifies two paths. -/
theorem forget_injective : Function.Injective (forget I) := by
  rintro ⟨i, j, p⟩ ⟨i', j', q⟩ h
  have hi : i = i' := Subtype.ext (congrArg Sigma.fst h)
  have hj : j = j' := Subtype.ext (congrArg (fun x => x.2.1) h)
  subst i' j'
  have he := eq_of_heq (Sigma.mk.inj h).2
  exact congrArg (fun t => (⟨i, j, t⟩ : Quiver.TotalPath (SurvivingQuiver I)))
    (mapPath_injective I p q (eq_of_heq (Sigma.mk.inj he).2))

/-- The linear inclusion on path bases. -/
noncomputable def push : pathAlgebra k (SurvivingQuiver I) →ₗ[k] pathAlgebra k Q :=
  liftLinear k (fun p => ofPath (forget I p))

@[simp]
theorem push_ofPath (p : Quiver.TotalPath (SurvivingQuiver I)) :
    push I (ofPath p) = ofPath (forget I p) :=
  liftLinear_ofPath k _ p

/-- Concatenation and zero products of noncomposable paths are preserved. -/
theorem push_mul (x y : pathAlgebra k (SurvivingQuiver I)) :
    push I (x * y) = push I x * push I y := by
  refine liftLinear_mul k (fun p => ofPath (forget I p)) ?_ ?_ x y
  · intro a b c p q
    simp only [forget, Prefunctor.mapPath_comp]
    exact ofPath_mul_ofPath_of_comp _ _
  · intro p q h
    exact ofPath_mul_ofPath_of_not_composable fun e => h (Subtype.ext e)

/-- The coefficient of an included path is unchanged. -/
theorem repr_push (x : pathAlgebra k (SurvivingQuiver I))
    (p : Quiver.TotalPath (SurvivingQuiver I)) :
    (pathAlgebraBasis k Q).repr (push I x) (forget I p) =
      (pathAlgebraBasis k (SurvivingQuiver I)).repr x p := by
  classical
  induction x using PathAlgebra.induction_linear with
  | zero => simp
  | add x y hx hy => simp only [map_add, add_apply, hx, hy]
  | single q c =>
    simp only [push, liftLinear_single, ← single_eq_smul_ofPath, pathAlgebraBasis_repr_single,
      pathAlgebraBasis_repr_single, Finsupp.single_apply, Finsupp.single_apply,
      (forget_injective I).eq_iff]

variable [I.IsTwoSided]

private theorem lift_path {i j : Q} (p : _root_.Quiver.Path i j)
    (hp : (ofPath ⟨i, j, p⟩ : pathAlgebra k Q) ∉ I) :
    ∃ q, forget I q = ⟨i, j, p⟩ := by
  induction p with
  | nil =>
    rw [← vertexIdempotent_eq_ofPath] at hp
    exact ⟨⟨⟨i, hp⟩, ⟨i, hp⟩, .nil⟩, rfl⟩
  | @cons j l p a ih =>
    rw [← ofArrow_mul_ofPath] at hp
    have ha : (ofArrow a : pathAlgebra k Q) ∉ I := fun h => hp (I.mul_mem_right _ h)
    have hl : vertexIdempotent k l ∉ I := fun h =>
      ha (by simpa only [vertexIdempotent_mul_ofArrow_self] using I.mul_mem_right (ofArrow a) h)
    obtain ⟨⟨⟨s, hs⟩, ⟨t, ht⟩, q⟩, he⟩ := ih (fun h => hp (I.mul_mem_left _ h))
    -- Expose both indices so that elimination also transports the last arrow.
    change (⟨s, t, (inclusion I).mapPath q⟩ : Quiver.TotalPath Q) = _ at he
    cases he
    exact ⟨⟨⟨i, hs⟩, ⟨l, hl⟩, q.cons ⟨a, ha⟩⟩, rfl⟩

private theorem surjective_push :
    Function.Surjective ((Ideal.Quotient.mkₐ k I).toLinearMap.comp (push I)) := by
  intro z
  obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective z
  -- Use the ring quotient map for the pathwise induction.
  change ∃ y, Ideal.Quotient.mk I (push I y) = Ideal.Quotient.mk I x
  induction x using PathAlgebra.induction_linear with
  | zero => exact ⟨0, by rw [map_zero]⟩
  | add x y hx hy =>
    obtain ⟨u, hu⟩ := hx
    obtain ⟨v, hv⟩ := hy
    exact ⟨u + v, by rw [map_add, map_add, hu, hv, map_add]⟩
  | single p c =>
    rw [single_eq_smul_ofPath]
    by_cases h : (ofPath p : pathAlgebra k Q) ∈ I
    · exact ⟨0, by rw [map_zero, map_zero, Ideal.Quotient.eq_zero_iff_mem.mpr
        (Submodule.smul_of_tower_mem I c h)]⟩
    obtain ⟨q, hq⟩ := lift_path I p.2.2 h
    exact ⟨c • ofPath q, by rw [map_smul, push_ofPath, hq]⟩

/-- The path inclusion becomes unital after passing to the original quotient. -/
noncomputable def presentation :
    pathAlgebra k (SurvivingQuiver I) →ₐ[k] pathAlgebra k Q ⧸ I :=
  AlgHom.ofLinearMap ((Ideal.Quotient.mkₐ k I).toLinearMap.comp (push I)) (by
    obtain ⟨x, hx⟩ := surjective_push I 1
    -- A surjective multiplicative map preserves one, even if the inclusion does not.
    change Ideal.Quotient.mk I (push I x) = 1 at hx
    change Ideal.Quotient.mk I (push I 1) = 1
    calc
      _ = Ideal.Quotient.mk I (push I 1) * Ideal.Quotient.mk I (push I x) := by
        rw [hx, mul_one]
      _ = 1 := by rw [← map_mul, ← push_mul, one_mul, hx]) (by
    intro x y
    -- Expand the linear composite to use multiplicativity of the quotient map.
    change Ideal.Quotient.mk I (push I (x * y)) = _
    rw [push_mul, map_mul]
    rfl)

/-- Every quotient class has a representative supported on the smaller quiver. -/
theorem presentation_surjective : Function.Surjective (presentation I) :=
  surjective_push I

@[simp]
theorem presentation_ofPath (p : Quiver.TotalPath (SurvivingQuiver I)) :
    presentation I (ofPath p) = Ideal.Quotient.mk I (ofPath (forget I p)) :=
  congrArg (Ideal.Quotient.mk I) (push_ofPath I p)

/-- Relations on the surviving quiver, pulled back from the original presentation. -/
noncomputable def ideal : Ideal (pathAlgebra k (SurvivingQuiver I)) :=
  RingHom.ker (presentation I).toRingHom

instance : (ideal I).IsTwoSided := by
  unfold ideal
  infer_instance

/-- Relations can be tested after inclusion in the original path algebra. -/
theorem mem_ideal {x : pathAlgebra k (SurvivingQuiver I)} :
    x ∈ ideal I ↔ push I x ∈ I :=
  Ideal.Quotient.eq_zero_iff_mem

@[simp]
theorem ofPath_mem_ideal {p : Quiver.TotalPath (SurvivingQuiver I)} :
    ofPath p ∈ ideal I ↔ ofPath (forget I p) ∈ I := by
  rw [mem_ideal, push_ofPath]

/-- Removing zero generators leaves the presented algebra unchanged. -/
noncomputable def quotientEquiv :
    (pathAlgebra k (SurvivingQuiver I) ⧸ ideal I) ≃ₐ[k] pathAlgebra k Q ⧸ I :=
  Ideal.quotientKerAlgEquivOfSurjective (f := presentation I) (presentation_surjective I)

@[simp]
theorem quotientEquiv_mk (x : pathAlgebra k (SurvivingQuiver I)) :
    quotientEquiv I (Ideal.Quotient.mk (ideal I) x) = Ideal.Quotient.mk I (push I x) :=
  Ideal.quotientKerAlgEquivOfSurjective_mk (f := presentation I) _ x

variable {I}

/-- Pulling the relations back along the inclusion preserves monomiality. -/
theorem isMonomialIdeal (h : IsMonomialIdeal I) : IsMonomialIdeal (ideal I) := by
  apply isMonomialIdeal_def.mpr
  intro x hx p hp
  rw [ofPath_mem_ideal]
  exact h.mem_iff.mp ((mem_ideal I).mp hx) _ (by rwa [repr_push])

end SurvivingQuiver

end TauCeti.PathAlgebra
