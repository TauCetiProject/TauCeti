/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LinearAlgebra.TensorPower.Basic
public import TauCeti.RepresentationTheory.Homological.ContCohomology.Cup.Assoc
public import TauCeti.RepresentationTheory.Tensor.Power

/-!
# Tensor powers of a discrete `G`-module with the diagonal action

Let `M` be an abelian group on which a monoid `G` acts by additive maps. The `h`-th tensor power
`M^{⊗h} = M ⊗_ℤ ⋯ ⊗_ℤ M` carries the **diagonal action**
`g • (x₀ ⊗ ⋯ ⊗ x_{h-1}) = g • x₀ ⊗ ⋯ ⊗ g • x_{h-1}`. For `M = μₙ`, the `n`-th roots of unity in a
separable closure of a field, this is the Galois module `μₙ^{⊗h}`, the coefficients of the
cohomological symbol on Milnor `K`-theory; for `h ≥ 1` it is the Tate twist `ℤ/n(h)`.

On `⨂[ℤ]^h M` itself a scalar action is the action through the base ring, so the diagonal action
lives on the type synonym `TauCeti.DiagonalTensorPower M h`. When `G` is a topological group and
`M` is a discrete `G`-module, `M^{⊗h}` is again a discrete `G`-module: an element is a finite sum
of pure tensors, and it is fixed by the open subgroup fixing their finitely many entries.

Concatenation of tensors is equivariant, so it gives coefficient pairings
`M^{⊗i} × M^{⊗j} → M^{⊗(i + j)}` (`TauCeti.DiagonalTensorPower.mulTopPairing`) and, appending a
single factor, `M^{⊗h} × M → M^{⊗(h + 1)}` (`TauCeti.DiagonalTensorPower.snocTopPairing`), along
which cup products of continuous cohomology classes with coefficients in tensor powers of `M` are
taken. Appending two factors one at a time agrees with appending their tensor product
(`TauCeti.DiagonalTensorPower.snocPairing_snocPairing`). This is the coefficient identity that
`TauCeti.TopPairing.cup_assoc` needs to reassociate an iterated cup product of degree-one classes
(`TauCeti.DiagonalTensorPower.cup_snocTopPairing_snocTopPairing`).

## Main definitions

* `TauCeti.DiagonalTensorPower M h`: the tensor power `M^{⊗h}` over `ℤ`, with the diagonal action
  of every monoid acting on `M`.
* `TauCeti.DiagonalTensorPower.tprod`: the pure tensor `x₀ ⊗ ⋯ ⊗ x_{h-1}`.
* `TauCeti.DiagonalTensorPower.mulPairing`: concatenation `M^{⊗i} × M^{⊗j} → M^{⊗(i + j)}`.
* `TauCeti.DiagonalTensorPower.snocPairing`: appending a factor, `M^{⊗h} × M → M^{⊗(h + 1)}`.
* `TauCeti.DiagonalTensorPower.tmulPairing`: the pairing `M × M → M^{⊗2}`, `(x, y) ↦ x ⊗ y`.
* `TauCeti.DiagonalTensorPower.mulTopPairing`, `TauCeti.DiagonalTensorPower.snocTopPairing`,
  `TauCeti.DiagonalTensorPower.tmulTopPairing`: the same three maps as coefficient pairings
  `TauCeti.TopPairing` of discrete `G`-modules.

## Main results

* `TauCeti.DiagonalTensorPower.smul_tprod`: the action is diagonal on pure tensors.
* `TauCeti.DiagonalTensorPower.addMonoidHom_ext`: additive maps out of `M^{⊗h}` are determined by
  their values on pure tensors.
* `TauCeti.DiagonalTensorPower.continuousSMul`: the tensor powers of a discrete `G`-module are
  discrete `G`-modules.
* `TauCeti.DiagonalTensorPower.smul_mulPairing`, `TauCeti.DiagonalTensorPower.smul_snocPairing`,
  `TauCeti.DiagonalTensorPower.smul_tmulPairing`: the pairings are equivariant.
* `TauCeti.DiagonalTensorPower.snocPairing_snocPairing`: appending `x` and then `y` is
  concatenation with `x ⊗ y`.
* `TauCeti.DiagonalTensorPower.cup_snocTopPairing_snocTopPairing`: for degree-one classes `y`, `z`,
  `(x ⌣ y) ⌣ z = x ⌣ (y ⌣ z)` with `y ⌣ z ∈ H²(G, M^{⊗2})`.

## References

* J.-P. Serre, *Galois Cohomology*, Springer (1997), Chapter I, §2.2, for discrete `G`-modules and
  their tensor products with the diagonal action.
* J. Neukirch, A. Schmidt, K. Wingberg, *Cohomology of Number Fields*, 2nd ed., Springer (2008),
  Chapter I, §4, for cup products along such pairings.
-/

public section

namespace TauCeti

open TensorProduct

universe u

variable (M : Type u) [AddCommGroup M]

/-- **The tensor power `M^{⊗h}` with the diagonal action**: the `h`-th tensor power `⨂[ℤ]^h M`
of an abelian group `M`, on which every monoid acting on `M` acts diagonally,
`g • (x₀ ⊗ ⋯ ⊗ x_{h-1}) = g • x₀ ⊗ ⋯ ⊗ g • x_{h-1}` (`TauCeti.DiagonalTensorPower.smul_tprod`).
It is a type synonym because on `⨂[ℤ]^h M` itself a scalar action is the action through the base
ring. -/
@[expose] def DiagonalTensorPower (h : ℕ) : Type _ := ⨂[ℤ]^h M

namespace DiagonalTensorPower

variable (h : ℕ)

instance : AddCommGroup (DiagonalTensorPower M h) :=
  inferInstanceAs (AddCommGroup (⨂[ℤ]^h M))

/-- The identification of the tensor power `⨂[ℤ]^h M` with `DiagonalTensorPower M h`. -/
def equiv : (⨂[ℤ]^h M) ≃+ DiagonalTensorPower M h := AddEquiv.refl _

variable {M h}

/-- The pure tensor `x₀ ⊗ ⋯ ⊗ x_{h-1}` of `M^{⊗h}`. -/
def tprod (x : Fin h → M) : DiagonalTensorPower M h :=
  equiv M h (PiTensorProduct.tprod ℤ x)

theorem equiv_tprod (x : Fin h → M) : equiv M h (PiTensorProduct.tprod ℤ x) = tprod x := (rfl)

/-- **Additive maps out of `M^{⊗h}` are determined by their values on pure tensors.** -/
@[ext]
theorem addMonoidHom_ext {N : Type*} [AddCommGroup N] {φ ψ : DiagonalTensorPower M h →+ N}
    (H : ∀ x, φ (tprod x) = ψ (tprod x)) : φ = ψ := by
  have hφψ : (φ.comp (equiv M h).toAddMonoidHom).toIntLinearMap =
      (ψ.comp (equiv M h).toAddMonoidHom).toIntLinearMap :=
    PiTensorProduct.ext (MultilinearMap.ext H)
  ext t
  obtain ⟨t, rfl⟩ := (equiv M h).surjective t
  exact LinearMap.congr_fun hφψ t

/-! ### The diagonal action -/

section Action

variable {G : Type*} [Monoid G] [DistribMulAction G M]

/-- **The diagonal action** of a monoid acting on `M` on its tensor power `M^{⊗h}`: the
tensor-power representation `Representation.tensorPower` of the action on `M`. -/
noncomputable instance : DistribMulAction G (DiagonalTensorPower M h) :=
  DistribMulAction.compHom (⨂[ℤ]^h M)
    (Representation.tensorPower (DistribMulAction.toModuleEnd ℤ M) h)

/-- The action of `g` on `M^{⊗h}` is `PiTensorProduct.map` of its action on every factor. -/
theorem smul_def (g : G) (t : DiagonalTensorPower M h) :
    g • t = equiv M h (PiTensorProduct.map (fun _ ↦ DistribMulAction.toModuleEnd ℤ M g)
      ((equiv M h).symm t)) := by
  rw [← Representation.tensorPower_apply]
  -- the instance is `DistribMulAction.compHom` of the tensor-power representation
  rfl

/-- **The action on `M^{⊗h}` is diagonal**: `g • (x₀ ⊗ ⋯ ⊗ x_{h-1}) = g • x₀ ⊗ ⋯ ⊗ g • x_{h-1}`. -/
@[simp]
theorem smul_tprod (g : G) (x : Fin h → M) : g • tprod x = tprod (g • x) := by
  simp [smul_def, ← equiv_tprod, Pi.smul_def]

/-- **The empty tensor `1 ∈ M^{⊗0} = ℤ` is invariant.** -/
theorem smul_tprod_elim0 (g : G) : g • tprod (Fin.elim0 : Fin 0 → M) = tprod Fin.elim0 := by
  rw [smul_tprod]
  exact congrArg tprod (Subsingleton.elim _ _)

end Action

/-! ### Discreteness -/

section Topology

instance : TopologicalSpace (DiagonalTensorPower M h) := ⊥

instance : DiscreteTopology (DiagonalTensorPower M h) := ⟨rfl⟩

variable {G : Type*} [Monoid G] [TopologicalSpace G] [DistribMulAction G M]
  [TopologicalSpace M] [DiscreteTopology M] [ContinuousSMul G M]

/-- **The tensor powers of a discrete `G`-module are discrete `G`-modules**: the diagonal action on
`M^{⊗h}` is continuous when the action on the discrete module `M` is. An element is a finite sum
of integer multiples of pure tensors, and `g ↦ g • (x₀ ⊗ ⋯ ⊗ x_{h-1})` factors through the
continuous map `g ↦ (g • x₀, …, g • x_{h-1})` to the discrete space `M^h`. -/
instance continuousSMul : ContinuousSMul G (DiagonalTensorPower M h) := by
  refine ⟨continuous_prod_of_discrete_right.2 fun t ↦ ?_⟩
  obtain ⟨t, rfl⟩ := (equiv M h).surjective t
  induction t using PiTensorProduct.induction_on with
  | smul_tprod r x =>
    have hx : Continuous fun g : G ↦ g • x :=
      continuous_pi fun i ↦ continuous_id.smul continuous_const
    refine (continuous_of_discreteTopology (f := fun y : Fin h → M ↦ r • tprod y)).comp hx
      |>.congr fun g ↦ ?_
    rw [Function.comp_apply, map_zsmul, equiv_tprod, smul_comm, smul_tprod]
  | add t u ht hu =>
    refine (continuous_of_discreteTopology
      (f := fun p : DiagonalTensorPower M h × DiagonalTensorPower M h ↦ p.1 + p.2)).comp
        (ht.prodMk hu) |>.congr fun g ↦ ?_
    rw [Function.comp_apply, map_add, smul_add]

end Topology

/-! ### Concatenation pairings -/

section Pairings

variable {G : Type*} [Monoid G] [DistribMulAction G M]

variable (M) in
/-- **Concatenation of tensors**, `M^{⊗i} × M^{⊗j} → M^{⊗(i + j)}`,
`(x₀ ⊗ ⋯ ⊗ x_{i-1}, y₀ ⊗ ⋯ ⊗ y_{j-1}) ↦ x₀ ⊗ ⋯ ⊗ x_{i-1} ⊗ y₀ ⊗ ⋯ ⊗ y_{j-1}`: the graded
multiplication of the tensor algebra. -/
noncomputable def mulPairing (i j : ℕ) :
    DiagonalTensorPower M i →+ DiagonalTensorPower M j →+ DiagonalTensorPower M (i + j) :=
  LinearMap.toAddMonoidHom'.comp
    ((TensorProduct.mk ℤ (⨂[ℤ]^i M) (⨂[ℤ]^j M)).compr₂
      TensorPower.mulEquiv.toLinearMap).toAddMonoidHom

@[simp]
theorem mulPairing_tprod_tprod {i j : ℕ} (x : Fin i → M) (y : Fin j → M) :
    mulPairing M i j (tprod x) (tprod y) = tprod (Fin.append x y) :=
  TensorPower.tprod_mul_tprod ℤ x y

/-- **Concatenation is equivariant** for the diagonal actions. -/
theorem smul_mulPairing {i j : ℕ} (g : G) (s : DiagonalTensorPower M i)
    (t : DiagonalTensorPower M j) :
    mulPairing M i j (g • s) (g • t) = g • mulPairing M i j s t := by
  -- concatenation is `TensorPower.mulEquiv`, which commutes with applying the action of `g` in
  -- every factor
  rw [smul_def, smul_def, smul_def]
  exact LinearMap.congr_fun (TauCeti.TensorPower.mulEquiv_comp_map_const i j
    (DistribMulAction.toModuleEnd ℤ M g)) (s ⊗ₜ t)

variable (M) in
/-- **Appending a factor**, `M^{⊗h} × M → M^{⊗(h + 1)}`,
`(x₀ ⊗ ⋯ ⊗ x_{h-1}, y) ↦ x₀ ⊗ ⋯ ⊗ x_{h-1} ⊗ y`. -/
noncomputable def snocPairing (h : ℕ) :
    DiagonalTensorPower M h →+ M →+ DiagonalTensorPower M (h + 1) :=
  LinearMap.toAddMonoidHom'.comp ((TensorProduct.mk ℤ (⨂[ℤ]^h M) M).compr₂
    (TauCeti.TensorPower.succEquiv ℤ M h).toLinearMap).toAddMonoidHom

@[simp]
theorem snocPairing_tprod (x : Fin h → M) (y : M) :
    snocPairing M h (tprod x) y = tprod (Fin.snoc x y) :=
  TauCeti.TensorPower.succEquiv_tprod_tmul ℤ M h x y

/-- **Appending a factor is equivariant** for the diagonal actions. -/
theorem smul_snocPairing (g : G) (t : DiagonalTensorPower M h) (y : M) :
    snocPairing M h (g • t) (g • y) = g • snocPairing M h t y := by
  have hsnoc (x : Fin h → M) :
      g • Fin.snoc (α := fun _ ↦ M) x y = Fin.snoc (α := fun _ ↦ M) (g • x) (g • y) := by
    funext k
    refine Fin.lastCases ?_ (fun k ↦ ?_) k <;> simp
  have hmaps : ((snocPairing M h).flip (g • y)).comp (DistribSMul.toAddMonoidHom _ g) =
      (DistribSMul.toAddMonoidHom _ g).comp ((snocPairing M h).flip y) := by
    ext x
    simp [hsnoc]
  exact DFunLike.congr_fun hmaps t

/-- The pair `![x, y]` is `x` with `y` appended. -/
private theorem snoc_const_eq_vecCons {α : Type*} (x y : α) :
    Fin.snoc (α := fun _ ↦ α) (fun _ : Fin 1 ↦ x) y = ![x, y] := by
  funext k
  fin_cases k <;> rfl

variable (M) in
/-- **The tensor product of two factors**, `M × M → M^{⊗2}`, `(x, y) ↦ x ⊗ y`. -/
noncomputable def tmulPairing : M →+ M →+ DiagonalTensorPower M 2 :=
  (snocPairing M 1).comp
    ((equiv M 1).toAddMonoidHom.comp (TauCeti.TensorPower.oneEquiv ℤ M).symm.toAddMonoidHom)

@[simp]
theorem tmulPairing_apply (x y : M) : tmulPairing M x y = tprod ![x, y] := by
  simp [tmulPairing, equiv_tprod, snoc_const_eq_vecCons]

/-- **The tensor product of two factors is equivariant** for the diagonal action. -/
theorem smul_tmulPairing (g : G) (x y : M) :
    tmulPairing M (g • x) (g • y) = g • tmulPairing M x y := by
  have hxy : g • ![x, y] = ![g • x, g • y] := by
    funext k
    fin_cases k <;> rfl
  rw [tmulPairing_apply, tmulPairing_apply, smul_tprod, hxy]

/-- **Appending two factors one at a time is concatenation with their tensor product**:
`(t ⊗ x) ⊗ y = t ⊗ (x ⊗ y)` in `M^{⊗(h + 2)}`. This is the coefficient identity behind the
associativity of the corresponding cup products. -/
theorem snocPairing_snocPairing (t : DiagonalTensorPower M h) (x y : M) :
    snocPairing M (h + 1) (snocPairing M h t x) y = mulPairing M h 2 t (tmulPairing M x y) := by
  have hmaps : ((snocPairing M (h + 1)).flip y).comp ((snocPairing M h).flip x) =
      ((mulPairing M h 2).flip (tmulPairing M x y)) := by
    ext z
    have hz : Fin.append z ![x, y] =
        Fin.snoc (α := fun _ ↦ M) (Fin.snoc (α := fun _ ↦ M) z x) y := by
      rw [← snoc_const_eq_vecCons, Fin.append_snoc, Fin.append_right_eq_snoc]
    simp [hz]
  exact DFunLike.congr_fun hmaps t

end Pairings

/-! ### Coefficient pairings and the reassociation of cup products -/

section Cup

variable (G : Type u) [Monoid G] [DistribMulAction G M]

variable (M) in
/-- Concatenation, `M^{⊗i} × M^{⊗j} → M^{⊗(i + j)}`, as a coefficient pairing of discrete
`G`-modules. -/
noncomputable def mulTopPairing (i j : ℕ) :
    TopPairing (ofDiscreteModule ℤ G (DiagonalTensorPower M i))
      (ofDiscreteModule ℤ G (DiagonalTensorPower M j))
      (ofDiscreteModule ℤ G (DiagonalTensorPower M (i + j))) :=
  ofDiscreteModulePairing (mulPairing M i j) smul_mulPairing

variable {G} in
@[simp]
theorem mulTopPairing_bil {i j : ℕ} (s : DiagonalTensorPower M i) (t : DiagonalTensorPower M j) :
    (mulTopPairing M G i j).bil s t = mulPairing M i j s t :=
  ofDiscreteModulePairing_bil_apply _ _ s t

variable [TopologicalSpace M] [DiscreteTopology M]

variable (M) in
/-- Appending a factor, `M^{⊗h} × M → M^{⊗(h + 1)}`, as a coefficient pairing of discrete
`G`-modules. -/
noncomputable def snocTopPairing (h : ℕ) :
    TopPairing (ofDiscreteModule ℤ G (DiagonalTensorPower M h)) (ofDiscreteModule ℤ G M)
      (ofDiscreteModule ℤ G (DiagonalTensorPower M (h + 1))) :=
  ofDiscreteModulePairing (snocPairing M h) smul_snocPairing

variable (M) in
/-- The tensor product `M × M → M^{⊗2}`, `(x, y) ↦ x ⊗ y`, as a coefficient pairing of discrete
`G`-modules. -/
noncomputable def tmulTopPairing :
    TopPairing (ofDiscreteModule ℤ G M) (ofDiscreteModule ℤ G M)
      (ofDiscreteModule ℤ G (DiagonalTensorPower M 2)) :=
  ofDiscreteModulePairing (tmulPairing M) smul_tmulPairing

variable {G}

@[simp]
theorem snocTopPairing_bil (t : DiagonalTensorPower M h) (x : M) :
    (snocTopPairing M G h).bil t x = snocPairing M h t x :=
  ofDiscreteModulePairing_bil_apply _ _ t x

@[simp]
theorem tmulTopPairing_bil (x y : M) : (tmulTopPairing M G).bil x y = tmulPairing M x y :=
  ofDiscreteModulePairing_bil_apply _ _ x y

theorem tmulTopPairing_def :
    tmulTopPairing M G = ofDiscreteModulePairing (tmulPairing M) smul_tmulPairing :=
  (rfl)

end Cup

section CupAssoc

variable {G : Type u} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [DistribMulAction G M]
  [TopologicalSpace M] [DiscreteTopology M]

/-- **Appending two degree-one classes one at a time is cupping with their tensor product**: for
`x ∈ Hᵐ(G, M^{⊗h})` and `y, z ∈ H¹(G, M)`, `(x ⌣ y) ⌣ z = x ⌣ (y ⌣ z)`, where `y ⌣ z` lives in
`H²(G, M^{⊗2})` and the right-hand side is transported from degree `m + (1 + 1)` to `m + 1 + 1`. -/
theorem cup_snocTopPairing_snocTopPairing (m : ℕ)
    (x : continuousCohomology m (ofDiscreteModule ℤ G (DiagonalTensorPower M h)))
    (y z : continuousCohomology 1 (ofDiscreteModule ℤ G M)) :
    (snocTopPairing M G (h + 1)).cup (m + 1) 1 ((snocTopPairing M G h).cup m 1 x y) z =
      (ContinuousCohomology.degreeCast _ (Nat.add_assoc m 1 1).symm).hom
        ((mulTopPairing M G h 2).cup m (1 + 1) x ((tmulTopPairing M G).cup 1 1 y z)) :=
  TopPairing.cup_assoc _ _ _ _ (fun (t : DiagonalTensorPower M h) (x y : M) ↦ by
    simp only [snocTopPairing_bil, mulTopPairing_bil, tmulTopPairing_bil]
    exact snocPairing_snocPairing t x y) m 1 1 x y z

end CupAssoc

end DiagonalTensorPower

end TauCeti
