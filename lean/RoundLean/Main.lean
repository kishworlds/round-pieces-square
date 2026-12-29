/-
Theorem 1 of the paper, with no hypotheses (Problem 59 of The Open Problems Project).  The statement is in `Statement.lean`.

The proof puts together the lower bound (`LowerBound/`) and the upper bound (`Assembly/UpperBound.lean`), whose steps are the
arguments of `upper_of` below: each of them is a statement named in `Assembly/Steps.lean` and proved in the file given here.
-/
import RoundLean.Assembly.UpperBound
import RoundLean.BoundaryPieces.Ring
import RoundLean.BoundaryPieces.NewHeads
import RoundLean.FlatSurface.LatticeStatements
import RoundLean.FlatSurface.Atlas
import RoundLean.FlatSurface.Alignment
import RoundLean.CellImages.GoodCells
import RoundLean.Mesh.MeshExists

namespace RoundLean

open Assembly in
/-- Theorem 1(ii) of the paper: for every `ε > 0` there is a finite convex partition of the unit square with all ratios below `γ* + ε` -/
theorem upper_bound : UpperBound :=
  upper_of
    Chain.headRing                                             -- the ring of boundary pieces (`BoundaryPieces/Ring.lean`)
    bdryMapStmt                                                -- the Riemann map and its boundary values (`Polygon/StarShaped.lean`)
    lattice                                                    -- a flat surface on the lattice (`FlatSurface/LatticeStatements.lean`)
    chartStmt                                                  -- charts of the flat surface (`FlatSurface/ChartExists.lean`)
    atlasStmt                                                  -- a finite atlas (`FlatSurface/Atlas.lean`)
    cellGood                                                   -- the images of the cells (`CellImages/GoodCells.lean`)
    (Walls.meshStmt alignStmt wallCoordStmt)                   -- the finite mesh (`Mesh/MeshExists.lean`)
    headsStmt                                                  -- the new boundary pieces (`BoundaryPieces/NewHeads.lean`)

/-- **Theorem 1.** (i) Every partition of the unit square into finitely many convex pieces has largest aspect ratio greater than `γ*`;
(ii) for every `ε > 0` there is one with largest aspect ratio less than `γ* + ε`; (iii) so the best ratio is exactly `γ*`. -/
theorem main : MainStatement := Assembly.main_of upper_bound

end RoundLean
