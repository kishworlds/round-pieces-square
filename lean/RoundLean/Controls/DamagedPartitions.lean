/-
Negative controls for the checker of `Explicit/Checker.lean`: it returns `false` for damaged certificates.
This is a test of the checker; it is not a proof that the damaged data do not describe a partition.
-/
import RoundLean.Explicit.Data68

namespace RoundLean.Controls.Partitions

open RoundLean.C68

/-- a piece with its first vertex moved up by 10⁻¹⁴ (used below on piece number 40) -/
def moved (p : Piece) : Piece := { p with v := match p.v with | [] => [] | a :: t => (a + 1) :: t }
/-- a piece traversed clockwise -/
def reversed (p : Piece) : Piece := { p with v := p.v.reverse }
/-- outer radius smaller by one unit -/
def tight (p : Piece) : Piece := { p with R := p.R - 1 }
/-- inner radius larger by 10⁻⁴ -/
def fat (p : Piece) : Piece := { p with r := p.r + 10000000000 }

/-- the unbroken certificate passes -/
theorem good : checkEdges (allEdges ps) bd = true := okE

/-- one vertex of one piece moved: two edges lose their partners -/
theorem broken_vertex : checkEdges (allEdges (ps.modify 40 moved)) bd = false := by decide +kernel
/-- a single oriented edge deleted from the list of all edges -/
theorem broken_edge : checkEdges ((allEdges ps).eraseIdx 100) bd = false := by decide +kernel
/-- a single oriented edge reversed -/
theorem reversed_edge : checkEdges ((allEdges ps).modify 100 swp) bd = false := by decide +kernel
/-- a piece missing -/
theorem missing_piece : checkEdges (allEdges (ps.eraseIdx 40)) bd = false := by decide +kernel
/-- a piece used twice: every edge still has a reverse, but the multiplicities are wrong -/
theorem double_piece : checkEdges (allEdges (ps ++ ps.drop 67)) bd = false := by decide +kernel
/-- an edge missing from the boundary of the square -/
theorem broken_boundary : checkEdges (allEdges ps) { bd with h := bd.h.tail } = false := by decide +kernel
/-- the right side of the square not reaching the corner -/
theorem short_side : checkBd { bd with rt := bd.rt.dropLast } = false := by decide +kernel

/-- a clockwise piece -/
theorem clockwise : (ps.map reversed).any (checkPiece 1299329217 1000000000) = false := by decide +kernel
/-- outer circles too small -/
theorem small_outer : (ps.map tight).all (checkPiece 1299329217 1000000000) = false := by decide +kernel
/-- inner circles too large -/
theorem large_inner : (ps.map fat).any (checkPiece 1299329217 1000000000) = false := by decide +kernel
/-- the bound on the aspect ratio lowered in the last digit -/
theorem smaller_gamma : ps.all (checkPiece 1299329216 1000000000) = false := by decide +kernel

end RoundLean.Controls.Partitions
