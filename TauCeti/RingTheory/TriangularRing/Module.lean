/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LinearAlgebra.TensorProduct.Balanced.Actions
public import TauCeti.RingTheory.KrullSchmidt.Indecomposable
public import TauCeti.RingTheory.TriangularRing.Basic
public import TauCeti.RingTheory.Idempotents.Module
import TauCeti.LinearAlgebra.TensorProduct.Balanced.FiniteDimensional

/-!
# Modules over the triangular ring of a bimodule

Let `M` be an `(E, D)`-bimodule, `X` a left `D`-module, `Y` a left `E`-module and
`f : M ⊗[D] X → Y` an `E`-linear map. The column vectors `(x, y)` with `x ∈ X` and `y ∈ Y` form a
left module over the triangular ring `[[D, 0], [M, E]]`, with

`[[d, 0], [m, e]] • (x, y) = (d • x, f (m ⊗ x) + e • y)`.

Every left module `N` arises in this way. If `e₁` and `e₂` are the diagonal idempotents, take
`X = e₁ N` and `Y = e₂ N`, with `f (m ⊗ x) = [[0, 0], [m, 0]] • x`; the isomorphism is
`(x, y) ↦ x + y`. The linear maps between two such modules are the pairs of linear maps that
commute with the structure maps `f`.

## Main definitions

* `TauCeti.TriangularRing.Triple f`: the module of column vectors.
* `TauCeti.TriangularRing.Triple.map`: the linear map given by a compatible pair of linear maps.
* `LinearMap.tripleSourceMap`, `LinearMap.tripleTargetMap`: the two
  components of a linear map.
* `TauCeti.TriangularRing.sourcePart`, `TauCeti.TriangularRing.targetPart`: the parts `e₁ N` and
  `e₂ N` of a module, over `D` and `E` respectively.
* `TauCeti.TriangularRing.partMap`: the structure map between the two parts.
* `TauCeti.TriangularRing.partEquiv`: the isomorphism between the module of column vectors over the
  two parts and the original module.

## Main results

* `TauCeti.TriangularRing.Triple.map_tripleSourceMap_tripleTargetMap`: every linear map is given by
  its two components.
* `TauCeti.TriangularRing.Triple.isIndecomposableModule_of_surjective`: if `X` is indecomposable and
  `f : M ⊗[D] X → Y` is surjective, the module of `f` is indecomposable.
* `TauCeti.TriangularRing.Triple.finite_iff`: if `M` is finitely generated over `E`, the module of
  `f : M ⊗[D] X → Y` is finitely generated exactly when `X` and `Y` are.

## References

* M. Auslander, I. Reiten, S. O. Smalø, *Representation Theory of Artin Algebras*,
  Cambridge University Press (1995), §III.2, pp. 71–74, for finitely generated modules over Artin
  algebras.
* The treatment of the two parts as additive subgroups fixed by the diagonal idempotents is adapted
  from unpublished Lean work of Haruhisa Enomoto on separated triangular algebras of square-zero
  extensions of commutative rings.
-/

public section

open scoped Pointwise
open MulOpposite TauCeti.BalancedTensorProduct

namespace TauCeti.TriangularRing

attribute [local instance 100] BalancedTensorProduct.leftModule

variable {D E M : Type*} [Semiring D] [Semiring E] [AddCommGroup M] [Module E M]
  [Module Dᵐᵒᵖ M] [SMulCommClass E Dᵐᵒᵖ M]

section Triple

variable {X Y : Type*} [AddCommGroup X] [Module D X] [AddCommMonoid Y] [Module E Y]

/-- The left module over the triangular ring given by a `D`-module `X`, an `E`-module `Y` and an
`E`-linear map `f : M ⊗[D] X → Y`. Its elements are the pairs `(x, y)`, read as column vectors, and
`[[d, 0], [m, e]] • (x, y) = (d • x, f (m ⊗ x) + e • y)`. -/
@[ext]
structure Triple (f : BalancedTensorProduct ℤ D M X →ₗ[E] Y) where
  /-- The source component. -/
  source : X
  /-- The target component. -/
  target : Y

namespace Triple

variable {f : BalancedTensorProduct ℤ D M X →ₗ[E] Y}

/-- An element is determined by the pair of its components. -/
theorem toProd_injective : Function.Injective fun z : Triple f ↦ (z.source, z.target) :=
  fun _ _ h ↦ Triple.ext congr($h.1) congr($h.2)

instance : Zero (Triple f) := ⟨⟨0, 0⟩⟩
instance : Add (Triple f) := ⟨fun z w ↦ ⟨z.source + w.source, z.target + w.target⟩⟩
instance : SMul ℕ (Triple f) := ⟨fun n z ↦ ⟨n • z.source, n • z.target⟩⟩

instance : AddCommMonoid (Triple f) :=
  toProd_injective.addCommMonoid _ rfl (fun _ _ ↦ rfl) fun _ _ ↦ rfl

section Group

variable {Z : Type*} [AddCommGroup Z] [Module E Z]
  {k : BalancedTensorProduct ℤ D M X →ₗ[E] Z} (z w : Triple k)

instance : Neg (Triple k) := ⟨fun z ↦ ⟨-z.source, -z.target⟩⟩
instance : Sub (Triple k) := ⟨fun z w ↦ ⟨z.source - w.source, z.target - w.target⟩⟩
instance : SMul ℤ (Triple k) := ⟨fun n z ↦ ⟨n • z.source, n • z.target⟩⟩

instance : AddCommGroup (Triple k) :=
  toProd_injective.addCommGroup _ rfl (fun _ _ ↦ rfl) (fun _ ↦ rfl) (fun _ _ ↦ rfl)
    (fun _ _ ↦ rfl) fun _ _ ↦ rfl

@[simp] theorem source_neg : (-z).source = -z.source := (rfl)
@[simp] theorem target_neg : (-z).target = -z.target := (rfl)
@[simp] theorem source_sub : (z - w).source = z.source - w.source := (rfl)
@[simp] theorem target_sub : (z - w).target = z.target - w.target := (rfl)

end Group

instance : SMul (TriangularRing D E M) (Triple f) :=
  ⟨fun t z ↦ ⟨t.source • z.source, f (tmul ℤ D t.arrow z.source) + t.target • z.target⟩⟩

variable (z w : Triple f) (t : TriangularRing D E M)

@[simp] theorem source_zero : (0 : Triple f).source = 0 := (rfl)
@[simp] theorem target_zero : (0 : Triple f).target = 0 := (rfl)
@[simp] theorem source_add : (z + w).source = z.source + w.source := (rfl)
@[simp] theorem target_add : (z + w).target = z.target + w.target := (rfl)
/-- The triangular ring acts on the source component through its source entry. -/
@[simp] theorem source_smul : (t • z).source = t.source • z.source := (rfl)

/-- On the target component the structure map enters through the entry below the diagonal. -/
@[simp]
theorem target_smul :
    (t • z).target = f (tmul ℤ D t.arrow z.source) + t.target • z.target := (rfl)

instance : Module (TriangularRing D E M) (Triple f) where
  one_smul z := by ext <;> simp
  mul_smul s t z := by
    ext
    · simp [mul_smul]
    · have h : f (tmul ℤ D (s.target • t.arrow) z.source) =
          s.target • f (tmul ℤ D t.arrow z.source) := by
        rw [← smul_tmul_left, map_smul]
      simp [add_tmul, balance, h, smul_add, mul_smul, add_assoc, add_left_comm]
  smul_zero t := by ext <;> simp
  smul_add t z w := by ext <;> simp [tmul_add, add_add_add_comm]
  add_smul s t z := by ext <;> simp [add_tmul, add_smul, add_add_add_comm]
  zero_smul z := by ext <;> simp

variable {X' Y' : Type*} [AddCommGroup X'] [Module D X'] [AddCommMonoid Y'] [Module E Y']
  {f' : BalancedTensorProduct ℤ D M X' →ₗ[E] Y'}

/-- A pair of linear maps compatible with the structure maps is a linear map of modules over the
triangular ring. -/
def map (g : X →ₗ[D] X') (h : Y →ₗ[E] Y')
    (w : ∀ m x, h (f (tmul ℤ D m x)) = f' (tmul ℤ D m (g x))) :
    Triple f →ₗ[TriangularRing D E M] Triple f' where
  toFun z := ⟨g z.source, h z.target⟩
  map_add' _ _ := by ext <;> simp
  map_smul' _ _ := by ext <;> simp [w]

section

variable (g : X →ₗ[D] X') (h : Y →ₗ[E] Y')
  (w : ∀ m x, h (f (tmul ℤ D m x)) = f' (tmul ℤ D m (g x)))

@[simp] theorem source_map : (map g h w z).source = g z.source := (rfl)
@[simp] theorem target_map : (map g h w z).target = h z.target := (rfl)

end

/-- The pair of identity maps is the identity. -/
@[simp]
theorem map_id :
    map (f := f) (f' := f) LinearMap.id LinearMap.id (fun _ _ ↦ rfl) = LinearMap.id :=
  LinearMap.ext fun _ ↦ rfl

/-- Composition of linear maps is componentwise. -/
theorem map_comp {X'' Y'' : Type*} [AddCommGroup X''] [Module D X''] [AddCommMonoid Y'']
    [Module E Y''] {f'' : BalancedTensorProduct ℤ D M X'' →ₗ[E] Y''}
    (g : X →ₗ[D] X') (h : Y →ₗ[E] Y')
    (w : ∀ m x, h (f (tmul ℤ D m x)) = f' (tmul ℤ D m (g x)))
    (g' : X' →ₗ[D] X'') (h' : Y' →ₗ[E] Y'')
    (w' : ∀ m x, h' (f' (tmul ℤ D m x)) = f'' (tmul ℤ D m (g' x))) :
    map (g' ∘ₗ g) (h' ∘ₗ h) (fun m x ↦ by simp [w, w']) = map g' h' w' ∘ₗ map g h w :=
  LinearMap.ext fun _ ↦ rfl

-- A separate head symbol keeps field notation from selecting the implicit linear maps
-- f and f' instead of the map between the two triples.
/-- The type of structure maps for a triple with given components. -/
@[expose]
def StructureMap (D E M X Y : Type*) [Semiring D] [Semiring E] [AddCommGroup M] [Module E M]
    [Module Dᵐᵒᵖ M] [SMulCommClass E Dᵐᵒᵖ M] [AddCommGroup X] [Module D X]
    [AddCommMonoid Y] [Module E Y] := BalancedTensorProduct ℤ D M X →ₗ[E] Y

/-- Read a structure map as an ordinary linear map. -/
abbrev StructureMap.linear (k : StructureMap D E M X Y) :
    BalancedTensorProduct ℤ D M X →ₗ[E] Y := k

section Components

variable {k : StructureMap D E M X Y} {k' : StructureMap D E M X' Y'}

/-- The source component of a linear map. -/
def _root_.LinearMap.tripleSourceMap
    (φ : Triple k.linear →ₗ[TriangularRing D E M]
      Triple k'.linear) : X →ₗ[D] X' where
  toFun x := (φ ⟨x, 0⟩).source
  map_add' x x' := by
    rw [← source_add, ← map_add]
    congr 2
    ext <;> simp
  map_smul' d x := by
    have h : (⟨d • x, 0⟩ : Triple k.linear) =
        (diagonalHom (d, 0) : TriangularRing D E M) • (⟨x, 0⟩ : Triple k.linear) := by
      ext <;> simp
    rw [h, map_smul]
    simp

/-- The target component of a linear map. -/
def _root_.LinearMap.tripleTargetMap
    (φ : Triple k.linear →ₗ[TriangularRing D E M]
      Triple k'.linear) : Y →ₗ[E] Y' where
  toFun y := (φ ⟨0, y⟩).target
  map_add' y y' := by
    rw [← target_add, ← map_add]
    congr 2
    ext <;> simp
  map_smul' e y := by
    have h : (⟨0, e • y⟩ : Triple k.linear) =
        (diagonalHom (0, e) : TriangularRing D E M) • (⟨0, y⟩ : Triple k.linear) := by
      ext <;> simp
    rw [h, map_smul]
    simp

end Components

section

variable (g : X →ₗ[D] X') (h : Y →ₗ[E] Y')
  (w : ∀ m x, h (f (tmul ℤ D m x)) = f' (tmul ℤ D m (g x)))

@[simp] theorem tripleSourceMap_map : (map g h w).tripleSourceMap = g :=
  LinearMap.ext fun _ ↦ rfl

@[simp] theorem tripleTargetMap_map : (map g h w).tripleTargetMap = h :=
  LinearMap.ext fun _ ↦ rfl

end

section

variable {k : StructureMap D E M X Y} {k' : StructureMap D E M X' Y'}
  (φ : Triple k.linear →ₗ[TriangularRing D E M] Triple k'.linear)

/-- The source component of a linear map, evaluated on column vectors. -/
theorem _root_.LinearMap.tripleSourceMap_apply (x : X) :
    φ.tripleSourceMap x = (φ ⟨x, 0⟩).source := (rfl)

/-- The target component of a linear map, evaluated on column vectors. -/
theorem _root_.LinearMap.tripleTargetMap_apply (y : Y) :
    φ.tripleTargetMap y = (φ ⟨0, y⟩).target := (rfl)

/-- A linear map sends the source component to the source component. -/
theorem apply_mk_zero (x : X) : φ ⟨x, 0⟩ = ⟨φ.tripleSourceMap x, 0⟩ := by
  have h : (⟨x, 0⟩ : Triple k.linear) = sourceIdempotent D E M • (⟨x, 0⟩ : Triple k.linear) := by
    ext <;> simp
  ext
  · rfl
  · rw [h, map_smul]
    simp

/-- A linear map sends the target component to the target component. -/
theorem apply_zero_mk (y : Y) : φ ⟨0, y⟩ = ⟨0, φ.tripleTargetMap y⟩ := by
  have h : (⟨0, y⟩ : Triple k.linear) = targetIdempotent D E M • (⟨0, y⟩ : Triple k.linear) := by
    ext <;> simp
  ext
  · rw [h, map_smul]
    simp
  · rfl

/-- The two components of a linear map commute with the structure maps. -/
theorem _root_.LinearMap.tripleTargetMap_apply_tmul (m : M) (x : X) :
    φ.tripleTargetMap (k.linear (tmul ℤ D m x)) =
      k'.linear (tmul ℤ D m (φ.tripleSourceMap x)) := by
  have h : (⟨0, k.linear (tmul ℤ D m x)⟩ : Triple k.linear) =
      arrowHom D E m • (⟨x, 0⟩ : Triple k.linear) := by
    ext <;> simp
  rw [LinearMap.tripleTargetMap_apply, h, map_smul, apply_mk_zero]
  simp

end

section

variable (φ : Triple f →ₗ[TriangularRing D E M] Triple f')

/-- Every linear map is given by its two components. -/
@[simp]
theorem map_tripleSourceMap_tripleTargetMap :
    map φ.tripleSourceMap φ.tripleTargetMap φ.tripleTargetMap_apply_tmul = φ := by
  refine LinearMap.ext fun z ↦ ?_
  have h : z = ⟨z.source, 0⟩ + ⟨0, z.target⟩ := by ext <;> simp
  conv_rhs => rw [h, map_add, apply_mk_zero φ z.source, apply_zero_mk φ z.target]
  ext <;> simp

end

section Finite

variable (f)

/-- The source component, as a semilinear map. -/
private def sourceLinear : Triple f →ₛₗ[sourceHom (D := D) (E := E) (M := M)] X where
  toFun := source
  map_add' := source_add
  map_smul' t z := by simp

private theorem mem_of_span_eq_top {R W : Type*} [Semiring R] [AddCommMonoid W] [Module R W]
    (P : Submodule (TriangularRing D E M) (Triple f)) (ι : W →+ Triple f)
    (a : R → TriangularRing D E M) (ha : ∀ r w, ι (r • w) = a r • ι w)
    {s : Set W} (hs : Submodule.span R s = ⊤) (h : ∀ x ∈ s, ι x ∈ P) (w : W) : ι w ∈ P := by
  have hw : w ∈ Submodule.span R s := hs ▸ Submodule.mem_top
  induction hw using Submodule.span_induction with
  | mem x hx => exact h x hx
  | zero => rw [map_zero]; exact P.zero_mem
  | add x y _ _ hx hy => rw [map_add]; exact P.add_mem hx hy
  | smul r x _ hx => rw [ha]; exact P.smul_mem _ hx

/-- A module over the triangular ring is finitely generated if its two components are. -/
instance [Module.Finite D X] [Module.Finite E Y] :
    Module.Finite (TriangularRing D E M) (Triple f) := by
  obtain ⟨s, hs⟩ := Module.Finite.fg_top (R := D) (M := X)
  obtain ⟨t, ht⟩ := Module.Finite.fg_top (R := E) (M := Y)
  refine ⟨Submodule.fg_def.mpr ⟨(fun x ↦ ⟨x, 0⟩) '' (s : Set X) ∪ (fun y ↦ ⟨0, y⟩) '' (t : Set Y),
    (s.finite_toSet.image _).union (t.finite_toSet.image _), eq_top_iff.mpr fun z _ ↦ ?_⟩⟩
  set P := Submodule.span (TriangularRing D E M)
    ((fun x ↦ (⟨x, 0⟩ : Triple f)) '' (s : Set X) ∪ (fun y ↦ ⟨0, y⟩) '' (t : Set Y))
  have h₁ := mem_of_span_eq_top f P
    (⟨⟨fun x : X ↦ ⟨x, 0⟩, rfl⟩, by intros; ext <;> simp⟩ : X →+ Triple f)
    (fun d ↦ diagonalHom (d, 0)) (by intros; ext <;> simp) hs
    (fun x hx ↦ Submodule.subset_span (.inl ⟨x, hx, rfl⟩))
  have h₂ := mem_of_span_eq_top f P
    (⟨⟨fun y : Y ↦ ⟨0, y⟩, rfl⟩, by intros; ext <;> simp⟩ : Y →+ Triple f)
    (fun e ↦ diagonalHom (0, e)) (by intros; ext <;> simp) ht
    (fun y hy ↦ Submodule.subset_span (.inr ⟨y, hy, rfl⟩))
  have hz : z = ⟨z.source, 0⟩ + ⟨0, z.target⟩ := by ext <;> simp
  exact hz ▸ P.add_mem (h₁ _) (h₂ _)

/-- If the bimodule is finitely generated over the target ring, a module over the triangular ring
is finitely generated exactly when its two components are. -/
theorem finite_iff [Module.Finite E M] :
    Module.Finite (TriangularRing D E M) (Triple f) ↔ Module.Finite D X ∧ Module.Finite E Y := by
  refine ⟨fun _ ↦ ?_, fun ⟨_, _⟩ ↦ inferInstance⟩
  have : RingHomSurjective (sourceHom (D := D) (E := E) (M := M)) :=
    ⟨fun d ↦ ⟨diagonalHom (d, 0), by simp⟩⟩
  have hX : Module.Finite D X := .of_surjective (sourceLinear f) fun x ↦ ⟨⟨x, 0⟩, rfl⟩
  refine ⟨hX, ⟨?_⟩⟩
  have := finite_left ℤ E D M X
  obtain ⟨s, hs⟩ := Module.Finite.fg_top (R := TriangularRing D E M) (M := Triple f)
  -- The range of the structure map and the target components of generators span the target.
  suffices h : LinearMap.range f ⊔ Submodule.span E (target '' (s : Set (Triple f))) = ⊤ by
    rw [← h]
    exact (Module.Finite.fg_top.map f).sup (Submodule.fg_span (s.finite_toSet.image _)) |>
      (LinearMap.range_eq_map f ▸ ·)
  refine eq_top_iff.mpr fun y _ ↦ ?_
  have h (z : Triple f) :
      z.target ∈ LinearMap.range f ⊔ Submodule.span E (target '' (s : Set (Triple f))) := by
    have hz : z ∈ Submodule.span (TriangularRing D E M) (s : Set (Triple f)) :=
      hs ▸ Submodule.mem_top
    induction hz using Submodule.span_induction with
    | mem z hz => exact Submodule.mem_sup_right (Submodule.subset_span ⟨z, hz, rfl⟩)
    | zero => exact Submodule.zero_mem _
    | add z w _ _ hz hw => exact Submodule.add_mem _ hz hw
    | smul t z _ hz =>
      exact Submodule.add_mem _ (Submodule.mem_sup_left ⟨_, rfl⟩) (Submodule.smul_mem _ _ hz)
  exact h ⟨0, y⟩

end Finite

section Indecomposable

/-- The elements of `X` whose column vectors lie in a given submodule. -/
private def sourceSubmodule (N : Submodule (TriangularRing D E M) (Triple f)) : Submodule D X where
  carrier := {x | (⟨x, 0⟩ : Triple f) ∈ N}
  zero_mem' := N.zero_mem
  add_mem' {x x'} hx hx' := by
    have h : (⟨x + x', 0⟩ : Triple f) = ⟨x, 0⟩ + ⟨x', 0⟩ := by ext <;> simp
    rw [Set.mem_ofPred_eq, h]
    exact N.add_mem hx hx'
  smul_mem' d x hx := by
    have h : (⟨d • x, 0⟩ : Triple f) =
        (diagonalHom (d, 0) : TriangularRing D E M) • (⟨x, 0⟩ : Triple f) := by
      ext <;> simp
    rw [Set.mem_ofPred_eq, h]
    exact N.smul_mem _ hx

private theorem isCompl_sourceSubmodule {N P : Submodule (TriangularRing D E M) (Triple f)}
    (h : IsCompl N P) : IsCompl (sourceSubmodule N) (sourceSubmodule P) := by
  refine ⟨Submodule.disjoint_def.mpr fun x hx hx' ↦
    congr($(Submodule.disjoint_def.mp h.disjoint _ hx hx').source), ?_⟩
  refine Submodule.codisjoint_iff_exists_add_eq.mpr fun x ↦ ?_
  obtain ⟨n, p, hn, hp, hnp⟩ := Submodule.codisjoint_iff_exists_add_eq.mp h.codisjoint ⟨x, 0⟩
  have key (z : Triple f) : (⟨z.source, 0⟩ : Triple f) = sourceIdempotent D E M • z := by
    ext <;> simp
  have hn' : (⟨n.source, 0⟩ : Triple f) ∈ N := key n ▸ N.smul_mem _ hn
  have hp' : (⟨p.source, 0⟩ : Triple f) ∈ P := key p ▸ P.smul_mem _ hp
  exact ⟨n.source, p.source, hn', hp', congr($(hnp).source)⟩

private theorem eq_top_of_sourceSubmodule_eq_top (hf : Function.Surjective f)
    {N : Submodule (TriangularRing D E M) (Triple f)} (h : sourceSubmodule N = ⊤) : N = ⊤ := by
  have h₁ (x : X) : (⟨x, 0⟩ : Triple f) ∈ N := (h ▸ Submodule.mem_top : x ∈ sourceSubmodule N)
  have h₂ (y : Y) : (⟨0, y⟩ : Triple f) ∈ N := by
    obtain ⟨z, rfl⟩ := hf y
    induction z using induction_on with
    | ht m x =>
      have hm : (⟨0, f (tmul ℤ D m x)⟩ : Triple f) =
          arrowHom D E m • (⟨x, 0⟩ : Triple f) := by
        ext <;> simp
      exact hm ▸ N.smul_mem _ (h₁ x)
    | ha z w hz hw =>
      have hzw : (⟨0, f (z + w)⟩ : Triple f) = ⟨0, f z⟩ + ⟨0, f w⟩ := by ext <;> simp
      exact hzw ▸ N.add_mem hz hw
  refine eq_top_iff.mpr fun z _ ↦ ?_
  have hz : z = ⟨z.source, 0⟩ + ⟨0, z.target⟩ := by ext <;> simp
  exact hz ▸ N.add_mem (h₁ _) (h₂ _)

/-- If the structure map `f : M ⊗[D] X → Y` is surjective and `X` is indecomposable, the module of
`f` is indecomposable: a direct summand containing `X` contains the image of `f`. -/
theorem isIndecomposableModule_of_surjective (hX : IsIndecomposableModule D X)
    (hf : Function.Surjective f) : IsIndecomposableModule (TriangularRing D E M) (Triple f) := by
  rw [isIndecomposableModule_iff_nontrivial_and_forall_isCompl] at hX ⊢
  obtain ⟨_, hX⟩ := hX
  refine ⟨(Function.LeftInverse.injective (g := Triple.source)
    (f := fun x : X ↦ (⟨x, 0⟩ : Triple f)) fun _ ↦ rfl).nontrivial, fun N P h ↦ ?_⟩
  have hs := isCompl_sourceSubmodule h
  refine (hX _ _ hs).imp (fun hN ↦ ?_) fun hP ↦ ?_
  · rw [hN] at hs
    rw [eq_top_of_sourceSubmodule_eq_top hf (eq_top_of_bot_isCompl hs)] at h
    exact eq_bot_of_isCompl_top h
  · rw [hP] at hs
    rw [eq_top_of_sourceSubmodule_eq_top hf (eq_top_of_isCompl_bot hs)] at h
    exact eq_bot_of_top_isCompl h

end Indecomposable

end Triple

end Triple

section Parts

variable (D E M) (N : Type*) [AddCommGroup N] [Module (TriangularRing D E M) N]

/-- The source part of a module: the elements fixed by the source idempotent. -/
@[expose]
def sourcePart : Submodule ℤ N := sourceIdempotent D E M • (⊤ : Submodule ℤ N)

/-- The target part of a module: the elements fixed by the target idempotent. -/
@[expose]
def targetPart : Submodule ℤ N := targetIdempotent D E M • (⊤ : Submodule ℤ N)

variable {N}

/-- The source part consists of the elements fixed by the source idempotent. -/
@[simp]
theorem mem_sourcePart {n : N} : n ∈ sourcePart D E M N ↔ sourceIdempotent D E M • n = n :=
  ((completeOrthogonalIdempotents D E M).idem 0).mem_smul_top_iff_smul_eq_self

/-- The target part consists of the elements fixed by the target idempotent. -/
@[simp]
theorem mem_targetPart {n : N} : n ∈ targetPart D E M N ↔ targetIdempotent D E M • n = n :=
  ((completeOrthogonalIdempotents D E M).idem 1).mem_smul_top_iff_smul_eq_self

variable {D E M}

/-- A matrix with zero target row maps every module into its source part. -/
theorem smul_mem_sourcePart {t : TriangularRing D E M} (h : sourceIdempotent D E M * t = t)
    (n : N) : t • n ∈ sourcePart D E M N :=
  smul_mem_smul_top_of_mul_eq_self h n

/-- A matrix with zero source row maps every module into its target part. -/
theorem smul_mem_targetPart {t : TriangularRing D E M} (h : targetIdempotent D E M * t = t)
    (n : N) : t • n ∈ targetPart D E M N :=
  smul_mem_smul_top_of_mul_eq_self h n

/-- A nonunital map lands in the corner of the image of one. -/
private def cornerHom {R A : Type*} [Semiring R] [Semiring A] {e : A}
    (he : IsIdempotentElem e) (i : R →ₙ+* A) (hi : i 1 = e) : R →+* he.Corner where
  toFun r := ⟨i r, (Subsemigroup.mem_corner_iff he).mpr (by
    rw [← hi, ← map_mul, ← map_mul, one_mul, mul_one]
    exact ⟨rfl, rfl⟩)⟩
  map_one' := Subtype.ext hi
  map_zero' := Subtype.ext (map_zero i)
  map_add' _ _ := Subtype.ext (map_add i _ _)
  map_mul' _ _ := Subtype.ext (map_mul i _ _)

/-- Restrict the corner action along a map taking one to the given idempotent. -/
@[instance_reducible]
private def cornerModule {R A : Type*} [Semiring R] [Semiring A] (V : Type*) [AddCommGroup V]
    [Module A V] {e : A} (he : IsIdempotentElem e) (i : R →ₙ+* A) (hi : i 1 = e) :
    Module R ↥(e • (⊤ : Submodule ℤ V)) :=
  Module.compHom ↥(e • (⊤ : Submodule ℤ V)) (cornerHom he i hi)

@[no_expose]
instance : Module D (sourcePart D E M N) :=
  cornerModule N (e := sourceIdempotent D E M)
    ((completeOrthogonalIdempotents D E M).idem 0)
    (diagonalHom.toNonUnitalRingHom.comp ((NonUnitalRingHom.id D).prod 0))
    (sourceIdempotent_def D E M).symm

@[no_expose]
instance : Module E (targetPart D E M N) :=
  cornerModule N (e := targetIdempotent D E M)
    ((completeOrthogonalIdempotents D E M).idem 1)
    (diagonalHom.toNonUnitalRingHom.comp ((0 : E →ₙ+* D).prod (NonUnitalRingHom.id E)))
    (targetIdempotent_def D E M).symm

/-- `D` acts on the source part through the diagonal matrices. -/
@[simp]
theorem coe_smul_sourcePart (d : D) (x : sourcePart D E M N) :
    ((d • x : sourcePart D E M N) : N) =
      (diagonalHom (d, 0) : TriangularRing D E M) • (x : N) := (rfl)

/-- `E` acts on the target part through the diagonal matrices. -/
@[simp]
theorem coe_smul_targetPart (e : E) (y : targetPart D E M N) :
    ((e • y : targetPart D E M N) : N) =
      (diagonalHom (0, e) : TriangularRing D E M) • (y : N) := (rfl)

variable (D E M N) in
/-- The action of the bimodule, from the source part to the target part. -/
private def arrowSMul : M →ₗ[ℤ] sourcePart D E M N →ₗ[ℤ] targetPart D E M N :=
  LinearMap.mk₂ ℤ
    (fun m x ↦ ⟨arrowHom D E m • (x : N), smul_mem_targetPart (by ext <;> simp) _⟩)
    (fun m m' x ↦ Subtype.ext <| by simp [add_smul])
    (fun n m x ↦ Subtype.ext <|
      map_zsmul (((smulAddHom (TriangularRing D E M) N).flip (x : N)).comp (arrowHom D E)) n m)
    (fun m x x' ↦ Subtype.ext (smul_add _ _ _))
    fun n m x ↦ Subtype.ext (smul_comm _ n _)

private theorem coe_arrowSMul (m : M) (x : sourcePart D E M N) :
    (arrowSMul D E M N m x : N) = arrowHom D E m • (x : N) := rfl

variable (D E M N) in
/-- The structure map of a module over the triangular ring, from the bimodule tensored with the
source part to the target part. It sends `m ⊗ x` to `[[0, 0], [m, 0]] • x`. -/
def partMap : BalancedTensorProduct ℤ D M (sourcePart D E M N) →ₗ[E] targetPart D E M N where
  toFun := lift (arrowSMul D E M N) fun d m x ↦ Subtype.ext <| by
    simp [coe_arrowSMul, coe_smul_sourcePart, smul_smul]
  map_add' := map_add _
  map_smul' e z := lift_smul_left E (arrowSMul D E M N)
    (fun d m x ↦ Subtype.ext <| by simp [coe_arrowSMul, smul_smul])
    (fun s m x ↦ Subtype.ext <| by simp [coe_arrowSMul, smul_smul]) e z

/-- The structure map is the action of the bimodule on the source part. -/
@[simp]
theorem coe_partMap_tmul (m : M) (x : sourcePart D E M N) :
    (partMap D E M N (tmul ℤ D m x) : N) = arrowHom D E m • (x : N) :=
  congrArg Subtype.val (lift_tmul _ _ m x)

variable (D E M) in
private def parts : N ≃ₗ[ℤ] sourcePart D E M N × targetPart D E M N :=
  (completeOrthogonalIdempotents D E M).smulTopPiEquiv.trans (LinearEquiv.piFinTwo ℤ _)

private theorem parts_symm_apply (x : sourcePart D E M N) (y : targetPart D E M N) :
    (parts D E M).symm (x, y) = (x : N) + y := by
  let e := ![sourceIdempotent D E M, targetIdempotent D E M]
  let v := (LinearEquiv.piFinTwo ℤ (fun i ↦ ↥(e i • (⊤ : Submodule ℤ N)))).symm (x, y)
  have h := (completeOrthogonalIdempotents D E M).smulTopPiEquiv_symm_apply (S := ℤ) v
  rw [Fin.sum_univ_two] at h
  exact h

variable (D E M N) in
/-- Every module over the triangular ring is the module of the triple of its source part, its
target part and the structure map between them. -/
def partEquiv : Triple (partMap D E M N) ≃ₗ[TriangularRing D E M] N where
  toFun z := z.source + z.target
  map_add' z w := by simp [add_add_add_comm]
  map_smul' t z := by
    obtain ⟨⟨x, hx⟩, ⟨y, hy⟩⟩ := z
    have hx' : t • x = (diagonalHom (t.source, 0) + arrowHom D E t.arrow) • x := by
      conv_lhs => rw [← (mem_sourcePart D E M).mp hx, smul_smul]
      congr 1
      ext <;> simp
    have hy' : t • y = (diagonalHom (0, t.target) : TriangularRing D E M) • y := by
      conv_lhs => rw [← (mem_targetPart D E M).mp hy, smul_smul]
      congr 1
      ext <;> simp
    simp [coe_smul_sourcePart, coe_smul_targetPart, hx', hy', add_smul, add_assoc]
  invFun n := ⟨(parts D E M n).1, (parts D E M n).2⟩
  left_inv z := by
    have h := (parts D E M).apply_symm_apply (z.source, z.target)
    rw [parts_symm_apply] at h
    exact Triple.ext congr($h.1) congr($h.2)
  right_inv n := (parts_symm_apply _ _).symm.trans ((parts D E M).symm_apply_apply n)

/-- The isomorphism adds the two components. -/
@[simp]
theorem partEquiv_apply (z : Triple (partMap D E M N)) :
    partEquiv D E M N z = (z.source : N) + z.target := (rfl)

/-- The source component of an element under the inverse isomorphism. -/
@[simp]
theorem coe_source_partEquiv_symm_apply (n : N) :
    (((partEquiv D E M N).symm n).source : N) = sourceIdempotent D E M • n :=
  (completeOrthogonalIdempotents D E M).coe_smulTopPiEquiv_apply (S := ℤ) n 0

/-- The target component of an element under the inverse isomorphism. -/
@[simp]
theorem coe_target_partEquiv_symm_apply (n : N) :
    (((partEquiv D E M N).symm n).target : N) = targetIdempotent D E M • n :=
  (completeOrthogonalIdempotents D E M).coe_smulTopPiEquiv_apply (S := ℤ) n 1

end Parts

end TauCeti.TriangularRing
