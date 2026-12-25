/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Defs
public import Mathlib.Topology.Instances.Matrix
public import Mathlib.Topology.LocallyConstant.Basic
public import TauCeti.LinearAlgebra.Matrix.SubringLift
public import TauCeti.Topology.LocallyConstant.CompactSupport
import Mathlib.Topology.Algebra.Group.Units
import Mathlib.Topology.Algebra.OpenSubgroup
import TauCeti.Topology.Algebra.Support.Extend
import TauCeti.Topology.Instances.Matrix
import TauCeti.Topology.LocallyConstant.Basic
import TauCeti.Topology.LocallyConstant.Compact

/-!
# Extension by zero from a compact open matrix slice

For finite row and column index types, extending a locally constant function by zero from the
matrices over a coefficient space, along an entrywise open embedding with closed range, gives a
locally constant function (`Topology.IsOpenEmbedding.isLocallyConstant_extend_matrix_map`). For
finite index types, a locally constant coefficient reduction gives locally constant, compactly
supported matrix data after extending by zero from the compact open slice of matrices over a
compact open coefficient subspace of an `R1Space`, which is closed there.

For finite index types, applying a locally constant map to every entry of a matrix is locally
constant (`IsLocallyConstant.matrix_map`). If a locally constant function `p` of matrices is
constant off a compact set, its translates `y ↦ p (g y)` form a locally constant family in the
invertible matrix `g` (`IsLocallyConstant.generalLinearGroup_mul`).

For a subring `O` of a ring `A` with a topology and a map `π : O → R`, a function of matrices over
`R` lifts to a function of matrices over `A` (`Subring.matrixLift`). If `A` is an `R1Space` and `O`
is compact, every lift has compact support (`Subring.hasCompactSupport_matrixLift`); the same holds
if addition on `A` is separately continuous and `O` is open and compact
(`Subring.hasCompactSupport_matrixLift_of_isOpen`). If the index types are finite, addition on `A`
is separately continuous, `O` is open and `π` is locally constant, every lift is locally constant
(`Subring.isLocallyConstant_matrixLift`); if moreover `O` is compact, the lift is a compactly
supported locally constant function of the matrix entries (`Subring.matrixLiftSchwartzBruhat`).

## References

The topology of the lifts is adapted from `New.liftIntegralFn` in
`src/Lib/General/LinearAlgebra/IntegralLattices.lean` and
`New.Exchange.liftFn_eq_and_isLocallyConstant_liftIntegralFn` in
`src/New/Determinant/Exchange/TheoremForPartners.lean` of
https://github.com/leanprover-community/riemann-hypothesis at commit `bc0e48a9c6` (Apache 2.0,
descended from https://github.com/lsernau/grh-lean).
-/

public section

/-- For finite row and column index types, applying a locally constant map to every entry of a
matrix is locally constant. -/
theorem IsLocallyConstant.matrix_map {m n R S : Type*} [Finite m] [Finite n] [TopologicalSpace R]
    {q : R → S} (hq : IsLocallyConstant q) :
    IsLocallyConstant fun M : Matrix m n R ↦ M.map q := by
  -- For the discrete topology on `S`, the matrices over `S` form a discrete space.
  let : TopologicalSpace S := ⊥
  have : DiscreteTopology S := ⟨rfl⟩
  exact (IsLocallyConstant.iff_continuous _).2 (continuous_id.matrix_map hq.continuous)

/-- If `p` is a locally constant function of `n × m` matrices that is constant off a compact set,
then its left translates `y ↦ p (g y)` form a locally constant family in `g ∈ GL_n(A)`. -/
theorem IsLocallyConstant.generalLinearGroup_mul {n m A C : Type*} [Fintype n] [DecidableEq n]
    [Semiring A] [TopologicalSpace A] [IsTopologicalSemiring A] {p : Matrix n m A → C}
    (hp : IsLocallyConstant p) {K : Set (Matrix n m A)} (hK : IsCompact K) {a : C}
    (hpK : ∀ y ∉ K, p y = a) :
    IsLocallyConstant fun (g : Matrix.GeneralLinearGroup n A) y ↦ p (g.val * y) :=
  hp.comp_of_leftInverse hK hpK (g := fun g y ↦ (g⁻¹).val * y)
    (fun g y ↦ by
      simp only [← Matrix.mul_assoc, ← Units.val_mul, inv_mul_cancel, Units.val_one,
        Matrix.one_mul])
    ((Units.continuous_val.comp continuous_fst).matrix_mul continuous_snd)
    ((Units.continuous_val.comp (continuous_inv.comp continuous_fst)).matrix_mul continuous_snd)

namespace Topology.IsOpenEmbedding

open Matrix Set

/-- For finite row and column index types, extension by zero along the entrywise map of an open
embedding with closed range preserves local constancy: the matrices over the coefficient space
form an open slice with closed range. -/
theorem isLocallyConstant_extend_matrix_map {m n R K E : Type*} [Finite m] [Finite n] [Zero E]
    [TopologicalSpace R] [TopologicalSpace K] {i : R → K} (hi : IsOpenEmbedding i)
    (hcl : IsClosed (range i)) {g : Matrix m n R → E} (hg : IsLocallyConstant g) :
    IsLocallyConstant (Function.extend (fun x : Matrix m n R ↦ x.map i) g 0) :=
  hg.extend_zero hi.matrix_map (IsClosedEmbedding.matrix_map ⟨hi.isEmbedding, hcl⟩).isClosed_range

end Topology.IsOpenEmbedding

namespace TauCeti

open Matrix Set Topology

/-- For finite row and column index types, pull a function on matrices back along an entrywise
locally constant map, then extend by zero along an open embedding of a compact coefficient space
into an `R1Space`. The result is locally constant and compactly supported. -/
theorem isLocallyConstant_hasCompactSupport_extend_matrix_map
    {m n R K S E : Type*} [Finite m] [Finite n] [Zero E]
    [TopologicalSpace R] [CompactSpace R] [TopologicalSpace K] [R1Space K]
    (i : R → K) (hi : IsOpenEmbedding i) (q : R → S)
    (hq : IsLocallyConstant q) (F : Matrix m n S → E) :
    let Φ := Function.extend (fun x : Matrix m n R ↦ x.map i) (fun x ↦ F (x.map q)) 0
    IsLocallyConstant Φ ∧ HasCompactSupport Φ := by
  intro Φ
  have hF : IsLocallyConstant fun x : Matrix m n R ↦ F (x.map q) := hq.matrix_map.comp F
  -- A compact open set in an `R1Space` is closed.
  have hcl : IsClosed (range i) := isClosed_of_closure_subset
    ((isCompact_range hi.continuous).closure_subset_of_isOpen hi.isOpen_range Subset.rfl)
  exact ⟨hi.isLocallyConstant_extend_matrix_map hcl hF,
    (continuous_id.matrix_map hi.continuous).hasCompactSupport_extend_zero_of_compactSpace _⟩

end TauCeti

namespace Subring

open Matrix Set

variable {A R C m n : Type*} [NonAssocRing A] [TopologicalSpace A] {O : Subring A} {π : O → R}

/-- If `A` is an `R1Space`, then over a compact subring `O` of `A` every lift has compact
support. -/
theorem hasCompactSupport_matrixLift [R1Space A] [Zero C] (hO : IsCompact (O : Set A))
    (f : Matrix m n R → C) : HasCompactSupport (O.matrixLift π f) := by
  have : CompactSpace O := isCompact_iff_compactSpace.mp hO
  rw [matrixLift_def]
  exact (continuous_id.matrix_map
    continuous_subtypeVal).hasCompactSupport_extend_zero_of_compactSpace _

variable [SeparatelyContinuousAdd A]

/-- If addition on `A` is separately continuous, then every lift from an open compact subring `O` of
`A` has compact support. -/
theorem hasCompactSupport_matrixLift_of_isOpen [Zero C] (hO : IsOpen (O : Set A))
    (hOc : IsCompact (O : Set A)) (f : Matrix m n R → C) :
    HasCompactSupport (O.matrixLift π f) := by
  have : CompactSpace O := isCompact_iff_compactSpace.mp hOc
  -- An open subring is closed, so the matrices with entries in `O` form a closed set.
  have hcl := (O.toAddSubgroup.isClosed_of_isOpen hO).isClosedEmbedding_subtypeVal
  rw [matrixLift_def]
  exact .intro' (isCompact_range (continuous_id.matrix_map continuous_subtypeVal))
    hcl.matrix_map.isClosed_range fun x hx ↦ Function.extend_apply' _ _ x hx

variable [Finite m] [Finite n]

/-- For finite index types and separately continuous addition on `A`, every lift along a locally
constant map `π : O → R` from an open subring `O` of `A` is locally constant. -/
theorem isLocallyConstant_matrixLift [Zero C] (hO : IsOpen (O : Set A))
    (hπ : IsLocallyConstant π) (f : Matrix m n R → C) :
    IsLocallyConstant (O.matrixLift π f) := by
  rw [matrixLift_def]
  exact hO.isOpenEmbedding_subtypeVal.isLocallyConstant_extend_matrix_map
    (O.toAddSubgroup.isClosed_of_isOpen hO).isClosedEmbedding_subtypeVal.isClosed_range
    (hπ.matrix_map.comp f)

variable [Semiring C] (hO : IsOpen (O : Set A)) (hOc : IsCompact (O : Set A))
  (hπ : IsLocallyConstant π) (f : Matrix m n R → C)

/-- For finite index types and separately continuous addition on `A`, the lift of `f` along a
locally constant map `π : O → R` from an open compact subring `O` of `A`, as a locally constant
function with compact support of the entries `(i, j) ↦ x i j` of a matrix `x`. -/
noncomputable def matrixLiftSchwartzBruhat : LocallyConstant.compactlySupported C (m × n → A) C :=
  LocallyConstant.compactlySupported.congrLeftₗ C C
    (Homeomorph.piCurry.symm : Matrix m n A ≃ₜ (m × n → A))
    ⟨⟨O.matrixLift π f, isLocallyConstant_matrixLift hO hπ f⟩,
      LocallyConstant.mem_compactlySupported.2 (hasCompactSupport_matrixLift_of_isOpen hO hOc f)⟩

/-- The lift, read on the entries of a matrix. -/
@[simp]
theorem matrixLiftSchwartzBruhat_apply (x : m × n → A) :
    (matrixLiftSchwartzBruhat hO hOc hπ f : LocallyConstant (m × n → A) C) x =
      O.matrixLift π f (Matrix.of fun i j ↦ x (i, j)) := by
  rw [matrixLiftSchwartzBruhat, LocallyConstant.compactlySupported.congrLeftₗ_apply]
  -- `Homeomorph.piCurry` curries `x`
  rfl

end Subring
