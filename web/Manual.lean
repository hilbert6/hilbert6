import VersoManual
import Manual.GNS
import Manual.Spectral
import Manual.Unbounded
import Manual.Stone
import Manual.Spacetime
import Manual.HaagKastler
import Manual.Curved
import Manual.ReehSchlieder
import Manual.TomitaTakesaki
import Manual.BorchersWedges
import Manual.PassivityBW
import Manual.QuantumMechanics
import Manual.Conventions
import Manual.NotProved
import Manual.FeatureTests

open Verso.Genre Manual

#doc (Manual) "hilbert6 reference manual" =>

This manual describes how hilbert6 encodes the mathematics of algebraic quantum field theory and
of quantum mechanics: which definitions the library makes, why they take the form they do, which
theorems it proves, and where they live. It has one chapter per section of Chapter 10 of the
blueprint, on algebraic quantum field theory, and one chapter, {ref "qm"}[The quantum mechanics
axioms], for Chapter 11. The
[tutorial](../tutorial/) introduces the subject; the
[API documentation](https://hilbert6.org/docs/) lists every declaration.
The library's conventions and design decisions are stated once, in the chapter
{ref "conventions"}[Conventions and design decisions], and the standard facts it does not prove
are listed in the {ref "not-proved"}[appendix].

{include 1 Manual.GNS}

{include 1 Manual.Spectral}

{include 1 Manual.Unbounded}

{include 1 Manual.Stone}

{include 1 Manual.Spacetime}

{include 1 Manual.HaagKastler}

{include 1 Manual.Curved}

{include 1 Manual.ReehSchlieder}

{include 1 Manual.TomitaTakesaki}

{include 1 Manual.BorchersWedges}

{include 1 Manual.PassivityBW}

{include 1 Manual.QuantumMechanics}

{include 1 Manual.Conventions}

{include 1 Manual.NotProved}

{include 1 Manual.FeatureTests}
