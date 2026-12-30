/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.FormalGroup.TopNilpotentPoint.Hom
import TauCeti.RingTheory.AdicCompletion.Topology
import TauCeti.RingTheory.Ideal.Maps

/-!
# Points of a formal group law in adically complete algebras

Let `F` be a formal group law over `R` and `I` an ideal of `R`. Every `R`-algebra `S` which is
complete for the `I`-adic filtration, such as a finite free algebra over an `I`-adically complete
ring, has a group `F.AdicPoint I S` of points: the elements of `S` with a power in `I S`, under
`x +_F y = F(x, y)`. These are the topologically nilpotent points of
`TauCeti.RingTheory.FormalGroup.TopNilpotentPoint.Basic` for the `I S`-adic topology, but no
topology appears here. The gain is functoriality: *every* `R`-algebra homomorphism is continuous
for these topologies, so `S ↦ F.AdicPoint I S` is a functor on all `I`-adically complete
`R`-algebras and all algebra homomorphisms between them (`FormalGroup.AdicPoint.map`). A
homomorphism of formal group laws acts on it naturally
(`TauCeti.FormalGroupHom.toAdicPointHom`).

A point `x` evaluates power series: `FormalGroup.AdicPoint.eval x : R⟦X⟧ →ₐ[R] S` sends `X` to `x`,
and it is the only `R`-algebra homomorphism which does (`FormalGroup.AdicPoint.eq_eval`). Again no
continuity is assumed. So the points of `F` in `S` correspond to the `R`-algebra homomorphisms
`R⟦X⟧ → S` which send `X` to an element with a power in `I S`. This condition on the image of `X` is
not automatic: for `I = 0` the identity of `R⟦X⟧` violates it, unless `R` is trivial.

## Main definitions

* `FormalGroup.AdicPoint F I S`: the points of `F` in the `I`-adically complete `R`-algebra `S`.
* `FormalGroup.AdicPoint.map`: functoriality in `S`.
* `FormalGroup.AdicPoint.eval`: evaluation of power series at a point.
* `TauCeti.FormalGroupHom.toAdicPointHom`: the action of a homomorphism of formal group laws.

## Main results

* `FormalGroup.AdicPoint.hasSum_val_add`: `x +_F y` is the sum of the series `F(x, y)`.
* `FormalGroup.AdicPoint.eq_eval`: an algebra homomorphism out of `R⟦X⟧` is determined by the
  image of `X`, if a power of that image lies in `I S`.
* `TauCeti.FormalGroupHom.val_toAdicPointHom`: a homomorphism acts by evaluating its series.

## References

* J. Lubin and J. Tate, *Formal complex multiplication in local fields*, Ann. of Math. 81
  (1965), 380–387, §1.
-/

public section

noncomputable section

open PowerSeries

variable {R : Type*} [CommRing R]

namespace FormalGroup

/-- The points of a formal group law `F` over `R` in an `R`-algebra `S`, for an ideal `I` of `R`:
the elements of `S` with a power in `I S`. If `S` is `I`-adically complete they form a group under
`x +_F y = F(x, y)`. For the `I S`-adic topology they are the topologically nilpotent points
(`FormalGroup.AdicPoint.toTopNilpotentPoint`). -/
@[ext]
structure AdicPoint (F : FormalGroup R) (I : Ideal R) (S : Type*) [CommRing S] [Algebra R S] where
  /-- The coordinate of a point. -/
  val : S
  /-- A power of the coordinate lies in `I S`. -/
  val_mem_radical : val ∈ (I.map (algebraMap R S)).radical

namespace AdicPoint

variable (F : FormalGroup R) (I : Ideal R) {S T U : Type*}
  [CommRing S] [Algebra R S] [CommRing T] [Algebra R T] [CommRing U] [Algebra R U]

/-- The zero point. The algebra `S` need not be complete. -/
instance : Zero (F.AdicPoint I S) where
  zero := ⟨0, zero_mem _⟩

variable {F I} in
@[simp]
theorem val_zero : (0 : F.AdicPoint I S).val = 0 := (rfl)

section Topology

variable [UniformSpace S] [IsUniformAddGroup S] [IsTopologicalRing S]

/-- For the `I S`-adic topology, the points in `S` are the topologically nilpotent points, with the
same coordinates. If `S` is complete this is an isomorphism of groups
(`FormalGroup.AdicPoint.toTopNilpotentPoint`). -/
private def equivTopNilpotentPoint (hS : IsAdic (I.map (algebraMap R S))) :
    F.AdicPoint I S ≃ F.TopNilpotentPoint S where
  toFun x := ⟨x.val, hS.isTopologicallyNilpotent_iff_mem_radical.mpr x.val_mem_radical⟩
  invFun x := ⟨x.val, hS.isTopologicallyNilpotent_iff_mem_radical.mp x.hasEval⟩
  left_inv _ := rfl
  right_inv _ := rfl

end Topology

variable [IsAdicComplete I S] [IsAdicComplete I T] [IsAdicComplete I U]

/-- The group structure on `F.AdicPoint I S` transported from the topologically nilpotent points for
the `I S`-adic topology. -/
@[instance_reducible]
private def addGroupAux : AddGroup (F.AdicPoint I S) :=
  letI : WithIdeal S := ⟨I.map (algebraMap R S)⟩
  have hS : IsAdic (I.map (algebraMap R S)) := WithIdeal.isAdic S
  haveI := (hS.isAdicComplete_iff_completeSpace_and_t2Space.mp ‹_›).1
  haveI := (hS.isAdicComplete_iff_completeSpace_and_t2Space.mp ‹_›).2
  (equivTopNilpotentPoint F I hS).addGroup

/-- The sum `x +_F y = F(x, y)` of two points. -/
@[no_expose]
instance : Add (F.AdicPoint I S) := (addGroupAux F I).toAdd

/-- The negative of a point, the value of the formal inverse of `F`. -/
@[no_expose]
instance : Neg (F.AdicPoint I S) := (addGroupAux F I).toNeg

/-- The points of `F` in an `I`-adically complete algebra form a group under
`x +_F y = F(x, y)`, with the zero point as neutral element. -/
instance : AddGroup (F.AdicPoint I S) where
  add_assoc := by exact (addGroupAux F I).add_assoc
  zero_add := by exact (addGroupAux F I).zero_add
  add_zero := by exact (addGroupAux F I).add_zero
  nsmul := nsmulRec
  zsmul := zsmulRec
  neg_add_cancel := by exact (addGroupAux F I).neg_add_cancel

variable {F I}

/-- For the `I S`-adic topology, the points in an `I`-adically complete algebra `S` are the
topologically nilpotent points, as a group. -/
def toTopNilpotentPoint [UniformSpace S] [IsUniformAddGroup S] [IsTopologicalRing S]
    [CompleteSpace S] [T2Space S] [IsLinearTopology S S] (hS : IsAdic (I.map (algebraMap R S))) :
    F.AdicPoint I S ≃+ F.TopNilpotentPoint S where
  __ := equivTopNilpotentPoint F I hS
  map_add' x y := by
    rename_i u hu _ _ _ _
    -- The `I S`-adic uniform structure is unique, so it is the one used to define the addition.
    let i : WithIdeal S := ⟨I.map (algebraMap R S)⟩
    obtain rfl : u = @WithIdeal.instUniformSpace S _ i :=
      IsUniformAddGroup.ext hu (@WithIdeal.instIsUniformAddGroup S _ i)
        (congrArg (fun t ↦ @nhds S t 0) hS)
    exact (equivTopNilpotentPoint F I hS).apply_symm_apply _

@[simp]
theorem val_toTopNilpotentPoint [UniformSpace S] [IsUniformAddGroup S] [IsTopologicalRing S]
    [CompleteSpace S] [T2Space S] [IsLinearTopology S S] (hS : IsAdic (I.map (algebraMap R S)))
    (x : F.AdicPoint I S) : (toTopNilpotentPoint hS x).val = x.val := (rfl)

@[simp]
theorem val_toTopNilpotentPoint_symm [UniformSpace S] [IsUniformAddGroup S] [IsTopologicalRing S]
    [CompleteSpace S] [T2Space S] [IsLinearTopology S S] (hS : IsAdic (I.map (algebraMap R S)))
    (x : F.TopNilpotentPoint S) : ((toTopNilpotentPoint (F := F) hS).symm x).val = x.val := (rfl)

/-- The points of a commutative formal group law form a commutative group. -/
instance [F.IsComm] : AddCommGroup (F.AdicPoint I S) where
  add_comm x y := by
    let _ : WithIdeal S := ⟨I.map (algebraMap R S)⟩
    have hS : IsAdic (I.map (algebraMap R S)) := WithIdeal.isAdic S
    obtain ⟨_, _⟩ := hS.isAdicComplete_iff_completeSpace_and_t2Space.mp ‹_›
    exact (toTopNilpotentPoint (F := F) hS).injective <| by
      rw [map_add, map_add, add_comm]

/-- **The sum of two points is a convergent series**: `x +_F y = ∑ aᵢⱼ xⁱ yʲ` in the `I S`-adic
topology, where `F(X, Y) = ∑ aᵢⱼ Xⁱ Yʲ`. -/
theorem hasSum_val_add (x y : F.AdicPoint I S) :
    letI := (I.map (algebraMap R S)).adicTopology
    HasSum (fun d : Fin 2 →₀ ℕ ↦
      MvPowerSeries.coeff d F.toPowerSeries • (x.val ^ d 0 * y.val ^ d 1)) (x + y).val := by
  let _ : WithIdeal S := ⟨I.map (algebraMap R S)⟩
  have hS : IsAdic (I.map (algebraMap R S)) := WithIdeal.isAdic S
  obtain ⟨_, _⟩ := hS.isAdicComplete_iff_completeSpace_and_t2Space.mp ‹_›
  have h := TopNilpotentPoint.hasSum_val_add F
    (toTopNilpotentPoint (F := F) hS x) (toTopNilpotentPoint hS y)
  rw [← map_add] at h
  exact h

/-! ### Evaluation of power series -/

/-- Evaluation of power series over `R` at a point `x` of a formal group law in an `I`-adically
complete `R`-algebra. It is the unique `R`-algebra homomorphism with `X ↦ x`
(`FormalGroup.AdicPoint.eq_eval`). It extends `PowerSeries.adicEval₂Hom` along `algebraMap R S`,
which evaluates at the elements of `I S`, to all elements with a power in `I S`. -/
def eval (x : F.AdicPoint I S) : R⟦X⟧ →ₐ[R] S :=
  letI : WithIdeal S := ⟨I.map (algebraMap R S)⟩
  have hS : IsAdic (I.map (algebraMap R S)) := WithIdeal.isAdic S
  haveI := (hS.isAdicComplete_iff_completeSpace_and_t2Space.mp ‹_›).1
  haveI := (hS.isAdicComplete_iff_completeSpace_and_t2Space.mp ‹_›).2
  letI : UniformSpace R := ⊥
  haveI : ContinuousSMul R S := DiscreteTopology.instContinuousSMul R S
  aeval (a := x.val) (toTopNilpotentPoint hS x).hasEval

@[simp]
theorem eval_coe (x : F.AdicPoint I S) (p : Polynomial R) :
    x.eval (p : R⟦X⟧) = Polynomial.aeval x.val p :=
  letI : WithIdeal S := ⟨I.map (algebraMap R S)⟩
  have hS : IsAdic (I.map (algebraMap R S)) := WithIdeal.isAdic S
  haveI := (hS.isAdicComplete_iff_completeSpace_and_t2Space.mp ‹_›).1
  haveI := (hS.isAdicComplete_iff_completeSpace_and_t2Space.mp ‹_›).2
  letI : UniformSpace R := ⊥
  haveI : ContinuousSMul R S := DiscreteTopology.instContinuousSMul R S
  aeval_coe (toTopNilpotentPoint hS x).hasEval p

@[simp]
theorem eval_X (x : F.AdicPoint I S) : x.eval X = x.val := by
  simpa using x.eval_coe Polynomial.X

/-- **Uniqueness of evaluation.** An `R`-algebra homomorphism `R⟦X⟧ → S` into an `I`-adically
complete algebra which sends `X` to a point `x` is evaluation at `x`. No continuity is
assumed. -/
theorem eq_eval {φ : R⟦X⟧ →ₐ[R] S} {x : F.AdicPoint I S} (h : φ X = x.val) : φ = x.eval := by
  obtain ⟨n, hn⟩ := x.val_mem_radical
  have : IsAdicComplete (I.map (algebraMap R S)) S :=
    (IsAdicComplete.map_algebraMap_iff I S).mpr ‹_›
  -- `S` is also complete for the ideal `I S + (x)`, which contains the value of `X`.
  have := IsAdicComplete.sup_span_singleton_of_pow_mem (M := S) hn
  exact MvPowerSeries.algHom_ext_of_mem (σ := Unit)
    (J := I.map (algebraMap R S) ⊔ Ideal.span {x.val}) (fun _ ↦ h.trans x.eval_X.symm) fun _ ↦
      h ▸ Ideal.mem_sup_right (Ideal.mem_span_singleton_self _)

/-- The negative of a point is the value of the formal inverse of `F`. -/
theorem val_neg (x : F.AdicPoint I S) : (-x).val = x.eval F.addInvX := by
  let _ : WithIdeal S := ⟨I.map (algebraMap R S)⟩
  have hS : IsAdic (I.map (algebraMap R S)) := WithIdeal.isAdic S
  obtain ⟨_, _⟩ := hS.isAdicComplete_iff_completeSpace_and_t2Space.mp ‹_›
  let _ : UniformSpace R := ⊥
  have : ContinuousSMul R S := DiscreteTopology.instContinuousSMul R S
  let e := toTopNilpotentPoint (F := F) hS
  rw [← val_toTopNilpotentPoint hS, map_neg, TopNilpotentPoint.val_neg_eq_eval₂]
  exact (congrFun (coe_aeval (e x).hasEval) _).symm

/-! ### Functoriality -/

variable (F I) in
/-- An `R`-algebra homomorphism `φ : S → T` maps points of `F` in `S` to points of `F` in `T`,
additively: `φ(F(x, y)) = F(φ(x), φ(y))`. No continuity is assumed. -/
def map (φ : S →ₐ[R] T) : F.AdicPoint I S →+ F.AdicPoint I T :=
  letI : WithIdeal S := ⟨I.map (algebraMap R S)⟩
  have hS : IsAdic (I.map (algebraMap R S)) := WithIdeal.isAdic S
  haveI := (hS.isAdicComplete_iff_completeSpace_and_t2Space.mp ‹_›).1
  haveI := (hS.isAdicComplete_iff_completeSpace_and_t2Space.mp ‹_›).2
  letI : WithIdeal T := ⟨I.map (algebraMap R T)⟩
  have hT : IsAdic (I.map (algebraMap R T)) := WithIdeal.isAdic T
  haveI := (hT.isAdicComplete_iff_completeSpace_and_t2Space.mp ‹_›).1
  haveI := (hT.isAdicComplete_iff_completeSpace_and_t2Space.mp ‹_›).2
  have hφ : Continuous φ := hS.continuous_of_map_le hT (f := (φ : S →+* T))
    (Ideal.map_map_algebraMap φ I).le
  (toTopNilpotentPoint hT).symm.toAddMonoidHom.comp <|
    (TopNilpotentPoint.map F ⟨φ, hφ⟩).comp (toTopNilpotentPoint hS).toAddMonoidHom

@[simp]
theorem val_map (φ : S →ₐ[R] T) (x : F.AdicPoint I S) : (map F I φ x).val = φ x.val := by
  let _ : WithIdeal S := ⟨I.map (algebraMap R S)⟩
  have hS : IsAdic (I.map (algebraMap R S)) := WithIdeal.isAdic S
  obtain ⟨_, _⟩ := hS.isAdicComplete_iff_completeSpace_and_t2Space.mp ‹_›
  let _ : WithIdeal T := ⟨I.map (algebraMap R T)⟩
  have hT : IsAdic (I.map (algebraMap R T)) := WithIdeal.isAdic T
  obtain ⟨_, _⟩ := hT.isAdicComplete_iff_completeSpace_and_t2Space.mp ‹_›
  exact TopNilpotentPoint.val_map F _ (toTopNilpotentPoint hS x)

@[simp]
theorem map_id : map F I (AlgHom.id R S) = AddMonoidHom.id _ :=
  AddMonoidHom.ext fun _ ↦ AdicPoint.ext (by simp)

theorem map_comp (ψ : T →ₐ[R] U) (φ : S →ₐ[R] T) :
    map F I (ψ.comp φ) = (map F I ψ).comp (map F I φ) :=
  AddMonoidHom.ext fun _ ↦ AdicPoint.ext (by simp)

/-- Evaluation at a point commutes with algebra homomorphisms. -/
theorem eval_map (φ : S →ₐ[R] T) (x : F.AdicPoint I S) :
    (map F I φ x).eval = φ.comp x.eval :=
  (eq_eval (by simp)).symm

end AdicPoint

end FormalGroup

namespace TauCeti.FormalGroupHom

open FormalGroup

variable {F G H : FormalGroup R} {S T : Type*} [CommRing S] [Algebra R S]
  [CommRing T] [Algebra R T] (I : Ideal R) [IsAdicComplete I S] [IsAdicComplete I T]

variable (S) in
/-- A homomorphism of formal group laws `f : F → G` acts on points in an `I`-adically complete
algebra by `x ↦ f(x)`. -/
def toAdicPointHom (f : FormalGroupHom F G) : F.AdicPoint I S →+ G.AdicPoint I S :=
  letI : WithIdeal S := ⟨I.map (algebraMap R S)⟩
  have hS : IsAdic (I.map (algebraMap R S)) := WithIdeal.isAdic S
  haveI := (hS.isAdicComplete_iff_completeSpace_and_t2Space.mp ‹_›).1
  haveI := (hS.isAdicComplete_iff_completeSpace_and_t2Space.mp ‹_›).2
  (AdicPoint.toTopNilpotentPoint hS).symm.toAddMonoidHom.comp <|
    (f.toTopNilpotentPointHom S).comp (AdicPoint.toTopNilpotentPoint hS).toAddMonoidHom

variable {I}

/-- A homomorphism of formal group laws acts on points by evaluating its series. -/
@[simp]
theorem val_toAdicPointHom (f : FormalGroupHom F G) (x : F.AdicPoint I S) :
    (f.toAdicPointHom S I x).val = x.eval f.toPowerSeries := by
  let _ : WithIdeal S := ⟨I.map (algebraMap R S)⟩
  have hS : IsAdic (I.map (algebraMap R S)) := WithIdeal.isAdic S
  obtain ⟨_, _⟩ := hS.isAdicComplete_iff_completeSpace_and_t2Space.mp ‹_›
  let _ : UniformSpace R := ⊥
  have : ContinuousSMul R S := DiscreteTopology.instContinuousSMul R S
  exact (f.val_toTopNilpotentPointHom _).trans
    (congrFun (coe_aeval (AdicPoint.toTopNilpotentPoint hS x).hasEval) _).symm

/-- The sum of the values of two homomorphisms `f` and `g` at a point `x` is the value at `x` of
their formal sum `G(f, g)`. -/
theorem val_toAdicPointHom_add_toAdicPointHom (f g : FormalGroupHom F G) (x : F.AdicPoint I S) :
    (f.toAdicPointHom S I x + g.toAdicPointHom S I x).val =
      x.eval (MvPowerSeries.subst ![f.toPowerSeries, g.toPowerSeries] G.toPowerSeries) := by
  let _ : WithIdeal S := ⟨I.map (algebraMap R S)⟩
  have hS : IsAdic (I.map (algebraMap R S)) := WithIdeal.isAdic S
  obtain ⟨_, _⟩ := hS.isAdicComplete_iff_completeSpace_and_t2Space.mp ‹_›
  let _ : UniformSpace R := ⊥
  have : ContinuousSMul R S := DiscreteTopology.instContinuousSMul R S
  let e := AdicPoint.toTopNilpotentPoint (F := F) hS
  let e' := AdicPoint.toTopNilpotentPoint (F := G) hS
  have h (k : FormalGroupHom F G) :
      e' (k.toAdicPointHom S I x) = k.toTopNilpotentPointHom S (e x) :=
    e'.apply_symm_apply _
  rw [← AdicPoint.val_toTopNilpotentPoint hS, map_add, h, h,
    val_toTopNilpotentPointHom_add_toTopNilpotentPointHom]
  exact (congrFun (coe_aeval (R := R) (e x).hasEval) _).symm

/-- The action of homomorphisms on points is natural in the algebra. -/
theorem toAdicPointHom_map (f : FormalGroupHom F G) (φ : S →ₐ[R] T) (x : F.AdicPoint I S) :
    f.toAdicPointHom T I (AdicPoint.map F I φ x) = AdicPoint.map G I φ (f.toAdicPointHom S I x) :=
  AdicPoint.ext (by simp [AdicPoint.eval_map])

@[simp]
theorem toAdicPointHom_id : (id F).toAdicPointHom S I = AddMonoidHom.id _ :=
  AddMonoidHom.ext fun _ ↦ AdicPoint.ext (by simp)

@[simp]
theorem toAdicPointHom_comp (g : FormalGroupHom G H) (f : FormalGroupHom F G) :
    (g.comp f).toAdicPointHom S I = (g.toAdicPointHom S I).comp (f.toAdicPointHom S I) := by
  let _ : WithIdeal S := ⟨I.map (algebraMap R S)⟩
  have hS : IsAdic (I.map (algebraMap R S)) := WithIdeal.isAdic S
  obtain ⟨_, _⟩ := hS.isAdicComplete_iff_completeSpace_and_t2Space.mp ‹_›
  ext x
  simp [toAdicPointHom]

end TauCeti.FormalGroupHom
