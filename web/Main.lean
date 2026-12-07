import VersoBlog
import Site

open Verso Genre Blog Site Syntax

/--
The hilbert6 website: the landing page and the About, Roadmap, Get Involved and Papers pages. The
tutorial and the reference manual are separate books (`TutorialMain.lean`, `ManualMain.lean`).
The wordmark icons, the hero background and the hero's turning picture of axiom 3 in
`static_files/` are copied to the site root, and the papers in `static_files/papers/` to `papers/`.
-/
def hilbert6Site : Verso.Genre.Blog.Site := site Site.FrontPage /
  "about" Site.About
  "roadmap" Site.Roadmap
  "get-involved" Site.GetInvolved
  "papers" Site.Papers /
    static "hilbert6.pdf" ← "static_files/papers/hilbert6.pdf"
  static "apple-touch-icon.png" ← "static_files/apple-touch-icon.png"
  static "favicon.png" ← "static_files/favicon.png"
  static "hero-wedge.svg" ← "static_files/hero-wedge.svg"
  static "axiom3-spin-light.svg" ← "static_files/axiom3-spin-light.svg"
  static "axiom3-spin-dark.svg" ← "static_files/axiom3-spin-dark.svg"

def main (args : List String) : IO UInt32 :=
  blogMain Site.theme hilbert6Site (options := args)
