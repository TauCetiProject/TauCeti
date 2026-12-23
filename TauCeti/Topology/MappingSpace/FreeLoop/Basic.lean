/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Topology.MappingSpace.FreeLoop

/-!
# Free-loop mapping spaces

This compatibility module re-exports `TauCeti.Topology.MappingSpace.FreeLoop`, which now provides
the free-loop mapping-space API on `main`. It keeps the historical `FreeLoop.Basic` import path
working without declaring duplicate names.
-/
