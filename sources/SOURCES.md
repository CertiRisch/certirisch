# Source archive

`sources/` holds only openly licensed third-party material, each file with its licence (table
below). Copyrighted sources (publishers' PDFs, books, theses, unlicensed notes and slides) are kept
on the maintainer's machine in `~/sources-local/`, are never committed, and are recorded here as
bibliographic entries only ("Catalogue of `~/sources-local/`" below; CLAUDE.md, "Mathematical
sources"). Sixteen PDFs committed here until 2026-11-21 moved there on that date (lead's approval;
`notes/pre-release-plan.md`); their old paths stay in `.gitignore` as a guard.

Generated 2026-10-29; the committed set reduced to openly licensed files on 2026-11-21.

| File | Work | Access and licence | Size | SHA-256 (first 16) |
|---|---|---|---|---|
| `chen2022-stability.pdf` | Chen, *Stability Problems in Symbolic Integration* (2022) | arXiv:2202.06305, CC BY 4.0 (arXiv's licence metadata, checked 2026-11-21) | 208K | `97942ae125b463ac` |
| `arxiv2510.pdf` | Jaoui & Kirby, *Integration in finite terms and exponentially algebraic functions* (2025) | arXiv:2510.26248, CC BY 4.0 (arXiv's licence metadata, checked 2026-11-21) | 684K | `d1ce410c05dc6ad9` |
| `du-gao-li-li-complete-reduction-for-derivatives-in-a-primitive-tower.pdf` | Du, Gao, Li & Li, *Complete Reduction for Derivatives in a Primitive Tower* (2025), arXiv:2510.13456v1 preprint of the ISSAC '25 paper. © the authors; licensed CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), redistributed unmodified | arXiv:2510.13456 | 704K | `45d86735409ec2e9` |
| `sympy-1.14.0-test_rationaltools.py` | SymPy 1.14.0, `sympy/integrals/tests/test_rationaltools.py` (tests of `ratint`); source of about 10 corpus integrands (task 11) | Copied 2026-10-29 from the `sympy==1.14.0` wheel from PyPI (installed in `~/venvs/risch`); SHA-256 matches the wheel's `RECORD`. © 2006-2023 SymPy Development Team, 3-clause BSD licence; redistributed unmodified with its licence, `sympy-1.14.0-LICENSE.txt` | 6K | `ed088f9e905797b9` |
| `sympy-1.14.0-LICENSE.txt` | The SymPy licence (3-clause BSD) accompanying the file above | From the same wheel (`sympy-1.14.0.dist-info/licenses/LICENSE`) | 8K (7885 bytes) | `07a5e9819f727b49` |
| `rubi-algebraic/` (40 `.m` files, `LICENSE`, `SHA256SUMS`) | Rubi's integration test suite, chapter "1 Algebraic functions" (all 40 files: 1.1 Binomial products, 1.2 Trinomial products, 1.3 Miscellaneous), in Mathematica syntax; the stage 2a corpus of ADR 0011 (`notes/research/adr11-rubi-alg-triage.py`). Untrusted data: parsed, never run | GitHub `RuleBasedIntegration/MathematicaSyntaxTestSuite` at commit `32b79cedb8a5a80e82e6db9f67e9cdf88cf11217` (2018-10-25), `raw.githubusercontent.com`, downloaded 2026-11-09 (lead's decision 4, 2026-11-09); every file's size matches the commit's tree listing. © 2018 Rule-based Integration, MIT licence (`rubi-algebraic/LICENSE`, from the same commit; identical to `corpus/LICENSE-rubi-testsuite.txt`); redistributed unmodified. Per-file SHA-256 in `rubi-algebraic/SHA256SUMS` | 8.3M | `7f97fa02d73a3ead` (of `SHA256SUMS`) |
| `rubi-trig/` (77 `.m` files, `LICENSE`, `SHA256SUMS`) | Rubi's integration test suite, chapter "4 Trig functions" (all 77 files: 4.1 Sine, 4.2 Cosine, 4.3 Tangent, 4.4 Cotangent, 4.5 Secant, 4.6 Cosecant, 4.7 Miscellaneous; the subdirectories flattened, every file name unique), in Mathematica syntax; the trig triage for planning (`notes/research/rubi-trig-triage.py`; lead, 2026-11-11). Untrusted data: parsed, never run | GitHub `RuleBasedIntegration/MathematicaSyntaxTestSuite` at commit `32b79cedb8a5a80e82e6db9f67e9cdf88cf11217` (2018-10-25), `raw.githubusercontent.com`, downloaded 2026-11-11; every file's size and git blob SHA-1 match the commit's tree listing. © 2018 Rule-based Integration, MIT licence (`rubi-trig/LICENSE`, from the same commit; identical to `rubi-algebraic/LICENSE`); redistributed unmodified. Per-file SHA-256 in `rubi-trig/SHA256SUMS` | 8.3M | `ffd16004fd9f3b71` (of `SHA256SUMS`) |

## Local copies (not committed)

These files are on the maintainer's machine in `~/sources-local/`, outside
any checkout, so sessions working in worktrees can read them; they are **not**
redistributed with the repository. They moved there from `sources/` on
2026-11-08 (each SHA-256 below re-checked after the move); their old
`sources/` paths stay in `.gitignore` as a guard against committing a copy. The nine rows from `silverman-…` to `masser-zannier-…` were added on 2026-11-09 (for the algebraic case's stage 2 scoping); `prolegomena-…` (Cassels & Flynn) and `rothstein-caviness-1979.pdf` on 2026-11-10; the six rows from `ax1971.pdf` to `singer-saunders-caviness-1985.pdf` on 2026-11-10 (for the special-functions future item, `notes/research/v2-scope.md` §8); the three `mumford-theta-…` rows on 2026-11-11 (the same item's genus ≥ 2 answers; added by the lead); `grant-formal-groups-genus-two.pdf` on 2026-11-11 (added by the lead, for the genus-2 kernel lemma); the two `coleman-…` rows on 2026-11-11 (added by the lead, for the any-genus torsion spike's p-adic Abel theorem on residue discs). Identification is from each file's title
or copyright page, not its filename. "OCR" means a searchable text layer over
page images; "typeset" means born-digital text. Files marked ⚑ are
also available publicly; see the links below the table.

| File | Work (edition as in the file) | Pages | Size | SHA-256 | Text layer | Completeness |
|---|---|---|---|---|---|---|
| `bronstein-symbolic-integration-i.pdf` | Bronstein, *Symbolic Integration I: Transcendental Functions*, 2nd ed. (Springer, 2005), ISBN 3-540-21493-3 | 331 | 16M (15888779 bytes) | `582952a6a77710b55de2f7eaa16115db1475e12a17eac48d99e17b314b976eeb` | OCR (Acrobat Paper Capture) | not re-checked here |
| `davenport-on-the-integration-of-algebraic-functions.pdf` | Davenport, *On the Integration of Algebraic Functions* (LNCS 102, Springer, 1981) | 204 | 13M (12995592 bytes) | `e1b36c34b16ace7a88978a493fab0874fa5883fff1a7f732bfdbbe7da110ffcc` | OCR (ocrmypdf/Tesseract) | not re-checked here |
| `Risch-AlgebraicPropertiesElementary-1979.pdf` | Risch, "Algebraic properties of the elementary functions of analysis", *Amer. J. Math.* 101(4) (1979) 743–759 (Johns Hopkins UP; JSTOR 2373917) | 18 | 1.7M (1729776 bytes) | `1b4415a8dee68c8eea72cf0d71414385a7b4d11be5b9afe51fe43077859f58d8` | OCR (JSTOR) | complete: JSTOR cover + pp. 743–759. Every page carries a JSTOR download stamp with an IP address |
| `geddes-czapor-labahn-algorithms-for-computer-algebra.pdf` | Geddes, Czapor & Labahn, *Algorithms for Computer Algebra* (Kluwer, 1992; ©1992), ISBN 0-7923-9259-0 | 593 | 7.9M (8196976 bytes) | `54d18226f178e42c961d732af0f26e2ffc15e0da2f2662f1120ab880aab675e7` | OCR (CVISION) | pp. 1–585 and front matter; the 8 printed pages missing (78, 110, 150, 204, 278, 336, 472, 574) are the pages before chapter openers, each following a chapter's last page (presumed blank) |
| `kaplansky-intro-to-differential-algebra.pdf` | Kaplansky, *An Introduction to Differential Algebra* (Hermann, Paris, 1957; Publ. Inst. Math. Univ. Nancago) | 61 | 5.9M (6170706 bytes) | `ce4455077e53aa34e4349ffb8befd3292e81daa62fcacaa10e3f4f1e14767559` | OCR (Internet Archive) | complete: title, contents, text through the bibliography; page numbers continuous |
| `kolchin-differential-algebra-and-algebraic-groups.pdf` | Kolchin, *Differential Algebra and Algebraic Groups* (Academic Press, New York and London, 1973; ©1973) | 458 | 19M (19413862 bytes) | `de8d1ede6fdb4358e87d66e1c789bdc76fafe7b49a41e9767de6589c51301adb` | OCR added locally (ocrmypdf/Tesseract, 2026-10-29) | pp. 1–446 except 434 and 440 (between bibliography, glossary and index; presumed blank); front matter in 14 of 18 pages (blank versos dropped) |
| `raab-singer-integration-in-finite-terms-fundamental-sources.pdf` | Raab & Singer (eds.), *Integration in Finite Terms: Fundamental Sources*, Texts & Monographs in Symbolic Computation (Springer, 2022), ISBN 978-3-030-98767-1 (eBook) | 303 | 11M (11166941 bytes) | `1e1a15b6e12b4df6c9855e815f44cd717a86e74d92994d44d35ab8077cd14954` | typeset, except the facsimiles of Rosenlicht (pp. 2–10, PDF pp. 10–18) and Ritt (pp. 32–136, PDF pp. 40–142), which are image-only | complete: front matter and pp. 1–305; the e-book omits blank versos before openers |
| `ritt-integration-in-finite-terms.pdf` | Ritt, *Integration in Finite Terms: Liouville's Theory of Elementary Methods* (Columbia University Press, 1948; ©1948) | 112 | 6.0M (6264899 bytes) | `a23aeedc7d9a977c4f768cdc15302fb4eccb14cc067990c048bcb806063181eb` | OCR | complete: front matter and pp. 1–100 (pp. 1–2, half-title and blank, are image-only) |
| `van-der-put-singer-galois-theory-of-linear-differential-equations.pdf` ⚑ | van der Put & Singer, *Galois Theory of Linear Differential Equations*: **authors' manuscript dated July 2002**, not the published Grundlehren 328 edition (Springer, 2003); page numbers differ from the book | 478 | 3.3M (3449390 bytes) | `520cddf44db32b0d23ececd110dab03f196b18399842bd58fa0e129012fba223` | typeset (dvips) | complete manuscript: pp. i–xvi and 1–462, numbering continuous |
| `richardson-elementary-constant-problem.pdf` ⚑ | Richardson, "The elementary constant problem", *ISSAC '92* (ACM, 1992) 108–116 | 9 | 932K (953577 bytes) | `5d59862cf21498cfec9a1eae50456fd95373124c7cf7e9e3ee880301d6e5db51` | OCR (ACM) | complete: pp. 108–116 |
| `richardson-fitch-the-identity-problem-for-elementary-functions-and-constants.pdf` ⚑ | Richardson & Fitch, "The identity problem for elementary functions and constants", *ISSAC '94* (ACM, 1994) 285–290 | 6 | 676K (688246 bytes) | `c1e8c77d48c9c02827f1c6007cb9725601ecf3decc631c681ef7fb71d30c1cf9` | OCR (ACM) | complete: pp. 285–290 |
| `bronstein-1990.pdf` | Bronstein, "Integration of elementary functions", *J. Symbolic Computation* 9 (1990) 117–173 (Academic Press; received 1 September 1988; a revised version of the author's 1987 Berkeley dissertation, footnote p.117) | 57 | 2.5M (2563158 bytes) | `d79c72a9b63a9e98a311e4eda4a4de6273851fcd933a7a91c9522bf5f5bf07f0` | OCR (Elsevier scan; formulas often garbled, check the page image) | complete: pp. 117–173; PDF page = printed page − 116 |
| `bronstein-2007-parallel.pdf` | Bronstein, "Structure theorems for parallel integration", *J. Symbolic Computation* 42 (2007) 757–769, doi:10.1016/j.jsc.2007.04.003 (Elsevier; received 4 June 2004, accepted 30 March 2007, online 20 April 2007; revision completed by Manuel Kauers after the author's death, footnote p.757). Renamed from `bronstein-2004.pdf` to match its publication year | 13 | 339K (346226 bytes) | `6ec62465d6417a9338f97deb0252bbed65fa463efd2217da0a19d53d10d6427f` | typeset (pdfeTeX) | complete: pp. 757–769 |
| `silverman-arithmetic-of-elliptic-curves.pdf` | Silverman, *The Arithmetic of Elliptic Curves*, 2nd ed., Graduate Texts in Mathematics 106 (Springer, 2009; ©2009, 1986), ISBN 978-0-387-09493-9, e-ISBN 978-0-387-09494-6, doi:10.1007/978-0-387-09494-6 | 534 | 3.0M (3089388 bytes) | `a32774d6e11f56ed854b3f9183df3889c09a0a637a631c458be87bb892fa526a` | typeset (embedded Minion fonts) | complete: front matter (PDF pp. 1–21) and pp. 1–513 (PDF page = printed page + 21), through the index; the unnumbered pages are chapter openers and pages printed "This page intentionally left blank" |
| `stichtenoth-algebraic-function-fields-and-codes.pdf` | Stichtenoth, *Algebraic Function Fields and Codes*, 2nd ed., Graduate Texts in Mathematics 254 (Springer, Berlin Heidelberg, 2009; ©2009), ISBN 978-3-540-76877-7, e-ISBN 978-3-540-76878-4 | 363 | 5.1M (5281825 bytes) | `fb8a41f7d9bff781de4a1408453711c54ddf71ceaee3bb95c985f6630defb548` | typeset (dvips, Acrobat Distiller) | front matter (PDF pp. 1–12) and pp. 1–355 except 66, 216, 242, 288, 310, 348 and 352, each the page before a chapter, references or index opener (presumed blank); PDF page = printed page + 12 through p. 65, then the offset drops by one at each gap (+5 in the index) |
| `Serre-GoodReductionAbelian-1968.pdf` | Serre & Tate, "Good reduction of abelian varieties", *Ann. of Math.* (2) 88(3) (1968) 492–517 (Princeton University; JSTOR 1970722; received March 18, 1968) | 27 | 768K (785618 bytes) | `d6c22fd23eb24e3e0da3c3518b76c17bf66709d7e208922cf610eaa22373ad2e` | OCR (JSTOR) | complete: JSTOR cover + pp. 492–517 (PDF page = printed page − 490). Every page carries a JSTOR download stamp with an IP address and date (2026-11-09) |
| `bronstein-risch-differential-equation-on-algebraic-curve.pdf` | Bronstein, "The Risch differential equation on an algebraic curve", pp. 241–246 of an ACM proceedings volume, ©1991 ACM, ISBN 0-89791-437-6 (the proceedings' title is not printed in the file) | 6 | 464K (472579 bytes) | `921476c74f2ab47e2a9577bed69f8795e2f47ed92159831b410802344b093918` | OCR (ACM scan; two-column layout, `pdftotext -raw` reads it in order; formulas garbled) | complete: pp. 241–246, references included |
| `davenport1986.pdf` | Davenport, "The Risch differential equation problem", *SIAM J. Comput.* 15(4) (1986) 903–918 (received September 1, 1983, revised June 12, 1985) | 16 | 2.0M (2044488 bytes) | `21fa9060fa41e517a85a1965178297fd678620b5496b637ea24930ea192c242d` | OCR (SIAM scan) | complete: pp. 903–918, references included. Every page carries a SIAM download stamp with an IP address and date (2012-12-30) |
| `hess-computing-riemann-roch-spaces-in-algebraic-function-fields.pdf` | Hess, "Computing Riemann–Roch spaces in algebraic function fields and related topics", *J. Symbolic Computation* 33 (2002) 425–445, doi:10.1006/jsco.2001.0513 (Elsevier; received 6 June 2001, accepted 13 November 2001) | 21 | 392K (398239 bytes) | `00dd57b4ee7de0e0b5322c9ac7a4a5ba1ca341244a17889182ab213281b47470` | typeset (pdfTeX) | complete: pp. 425–445 |
| `van-hoeij-algorithm-computing-integral-basis-in-algebraic-function-field.pdf` | van Hoeij, "An algorithm for computing an integral basis in an algebraic function field", *J. Symbolic Computation* 18 (1994) 353–363 (Academic Press; received 6 September 1993) | 11 | 336K (340125 bytes) | `811b958af07957f9cf9778c62f9c49e3ebd2e437bdc167b8cb2840af39499145` | **none**: image only (200 dpi bilevel scan; identified from the page images) | complete: pp. 353–363, references included |
| `MILLER-DISSERTATION.pdf` | Miller, *On the Integration of Elementary Functions: Computing the Logarithmic Part*, PhD dissertation, Texas Tech University, May 2012 (advisor Lourdes Juan; ©2012 Brian L. Miller) | 49 | 412K (419062 bytes) | `8422495b126838724dd568d5cf61014486b5099d52f92dea90c79544ce06e8a0` | typeset | complete: title page, pp. ii–v and 1–43 (PDF page = printed page + 6), through the bibliography |
| `masser-zannier-torsion-points-pells-equation-integration-in-finite-terms.pdf` | Masser & Zannier, "Torsion points, Pell's equation, and integration in elementary terms", *Acta Math.* 225 (2020) 227–312, doi:10.4310/ACTA.2020.v225.n2.a2 (©2020 Institut Mittag-Leffler; received March 4, 2018, revised June 26, 2020) | 87 | 948K (966709 bytes) | `6a83c5afeb85fc1e15ac9433621bfd61dedc393687f8431c10ec6d28c6af081c` | typeset | complete: pp. 227–313 (PDF page = printed page − 226); the first page's citation line says 227–312, but the article's references, addresses and dates run onto p. 313. Every page carries the same 44-character download identifier (twice) |
| `prolegomena-to-a-middlebrow-arithmetic-of-curves-of-genus-2.pdf` | Cassels & Flynn, *Prolegomena to a Middlebrow Arithmetic of Curves of Genus 2*, London Mathematical Society Lecture Note Series 230 (Cambridge University Press, 1996; ©1996; first published 1996, transferred to digital printing 2005), ISBN 978-0-521-48370-4 (paperback; ISBN-10 0-521-48370-0); edition and printing from the copyright page (PDF p. 5) | 234 | 4.4M (4589097 bytes) | `2372cddd4328c01c18e2c52d78f26c3d66834f55b3aff6688dfebda808ed733c` | OCR (text layer over 300 dpi page images; e.g. `k` read as `fc`, so check formulas against the page images) | complete: front matter (PDF pp. 1–15: p. 1 blank, the series list, title, copyright, contents pp. v–viii, foreword p. ix, background pp. xi–xiv) and pp. 1–219 (PDF page = printed page + 15), through Appendices I–II (MAPLE programs pp. 190–203, ftp files p. 204), the bibliography (pp. 207–218) and the one-page index (p. 219); no page without text from PDF p. 16 on. Torsion: Ch. 7 §4 ("Torsion in the kernel of reduction", p. 70) and Ch. 8 ("Torsion", pp. 75–87) |
| `rothstein-caviness-1979.pdf` | Rothstein & Caviness, "A structure theorem for exponential and primitive functions", *SIAM J. Comput.* 8(3) (August 1979) 357–367 (©1979 SIAM; received May 23, 1978); identified from its first page | 11 | 1.2M (1161172 bytes) | `662dc16b457ed9a6d458d271f2724f3970e37964cd94d88d33a90e5d38ad8dc1` | OCR (SIAM scan, 600 dpi page images) | complete: pp. 357–367 (PDF page = printed page − 356), references included ([1]–[13]). Every page carries a SIAM download stamp with an IP address and date ("Downloaded 12/25/12") |
| `ax1971.pdf` | Ax, "On Schanuel's conjectures", *Ann. of Math.* (2) 93(2) (March 1971) 252–268 (JSTOR 1970774; received November 13, 1969); identified from its first page | 18 | 1021K (1045443 bytes) | `b2d52da62285f3c40beeed3f5a8f7d9e29858923133000e2257458aa76ce3077` | OCR (JSTOR; 600 dpi page images) | complete: JSTOR cover + pp. 252–268 (PDF page = printed page − 250), references included. Every page carries a JSTOR download stamp with an IP address and date (3 Sep 2013) |
| `ax-i-1972.pdf` | Ax, "Some topics in differential algebraic geometry I: Analytic subgroups of algebraic groups", *Amer. J. Math.* 94(4) (October 1972) 1195–1204 (Johns Hopkins UP; JSTOR 2373569; received December 3, 1971); identified from its first page | 11 | 818K (836775 bytes) | `50f2ab75cbfc13bfcdf4ad09a9a41f825739b7fd868680cefef2581e14e1fc97` | OCR (JSTOR; 600 dpi page images) | complete: JSTOR cover + pp. 1195–1204 (PDF page = printed page − 1193), references included. Every page carries a JSTOR download stamp with an IP address and date (12 Dec 2014) |
| `ax-ii-1972.pdf` | Ax, "Some topics in differential algebraic geometry II: On the zeros of theta functions", *Amer. J. Math.* 94(4) (October 1972) 1205–1213 (Johns Hopkins UP; JSTOR 2373570; received December 3, 1971); identified from its first page | 10 | 637K (652217 bytes) | `f1872cb1fa3e5ce5c5874c1c48362ca62471c3e2a85151275ac67777acea4e4f` | OCR (JSTOR; 600 dpi page images) | complete: JSTOR cover + pp. 1205–1213 (PDF page = printed page − 1203), references included. Every page carries a JSTOR download stamp with an IP address and date (12 Dec 2014) |
| `cherry1985.pdf` | Cherry, "Integration in finite terms with special functions: the error function", *J. Symbolic Computation* 1 (1985) 283–302 (Academic Press; received 20 December 1984); identified from its first page | 20 | 938K (960152 bytes) | `5312242c482e982366e5349a17d3c91a4010c455639613cddc841a91ea79ec50` | OCR (Elsevier scan, OmniPage; 300 dpi page images; formulas garbled, check the page image) | complete: pp. 283–302 (PDF page = printed page − 282) |
| `cherry1986.pdf` | Cherry, "Integration in finite terms with special functions: the logarithmic integral", *SIAM J. Comput.* 15(1) (February 1986) 1–21 (©1986 SIAM; received November 22, 1983, revised August 16, 1984); identified from its first page | 21 | 2.2M (2230111 bytes) | `783dacc8f78b366357d4c31cc426c7f0539b550193546467e013de913294fed8` | OCR (SIAM scan, 600 dpi page images) | complete: pp. 1–21 (PDF page = printed page). Every page carries a SIAM download stamp with an IP address and date ("Downloaded 11/23/14") |
| `singer-saunders-caviness-1985.pdf` | Singer, Saunders & Caviness, "An extension of Liouville's theorem on integration in finite terms", *SIAM J. Comput.* 14(4) (November 1985) 966–990 (©1985 SIAM; received March 19, 1982, final revised form July 5, 1984); identified from its first page | 25 | 2.5M (2559356 bytes) | `d3101ac1e65c5171c4a70ff0fbb694fc5d5d807bdf038b04f69bd1b2b4e19583` | OCR (SIAM scan, 600 dpi page images) | complete: pp. 966–990 (PDF page = printed page − 965). Every page carries a SIAM download stamp with an IP address and date ("Downloaded 12/25/12") |
| `mumford-theta-i.pdf` | Mumford, *Tata Lectures on Theta I*, with the collaboration of C. Musili, M. Nori, E. Previato and M. Stillman; Modern Birkhäuser Classics reprint (Birkhäuser, Boston, 2007) of the 1983 edition (*Progress in Mathematics* 28), ISBN 978-0-8176-4572-4; the 1983 edition's copyright page (third printing, 1994) is reproduced inside. Chapter I (theta functions in one variable) and Chapter II (theta functions in several variables). Added by the lead, 2026-11-11 | 248 | 5.0M (5236021 bytes) | `a8c778fdc0d3202c4a6b8c448fc87a1402b481424c42e26fc63ac6948b275841` | OCR (scan; Adobe Acrobat 6.0) | complete as far as checked: front matter and contents, printed pp. 1–235 ending with Chapter II's last section; PDF page = printed page + 13 |
| `mumford-theta-ii.pdf` | Mumford, *Tata Lectures on Theta II: Jacobian theta functions and differential equations*, with the collaboration of C. Musili, M. Nori, E. Previato, M. Stillman and H. Umemura; Modern Birkhäuser Classics reprint (Birkhäuser, Boston, 2007) of the 1984 edition (*Progress in Mathematics* 43), ISBN 978-0-8176-4569-4. Chapter III: IIIa, an elementary construction of hyperelliptic Jacobians; IIIb, Fay's trisecant identity for Jacobian theta functions; IIIc, H. Umemura, resolution of algebraic equations by theta constants (as titled in the contents). Added by the lead, 2026-11-11 | 285 | 5.3M (5519059 bytes) | `7e0a253429b5c8ffc19a3327b1e332911bfa707a21221270fe4ff688aff3a4e2` | OCR (scan; Acrobat 9.0 Paper Capture) | complete as far as checked: front matter and contents, printed pp. 3.1–3.272 ending with IIIc's bibliography; PDF page = printed page + 13 |
| `mumford-theta-iii.pdf` | Mumford, with M. Nori and P. Norman, *Tata Lectures on Theta III*; Modern Birkhäuser Classics reprint (Birkhäuser, Boston, 2007) of the 1991 edition (*Progress in Mathematics* 97), ISBN 978-0-8176-4570-0. Heisenberg groups and algebraic theta functions, §§1–10 and two appendices. Added by the lead, 2026-11-11 | 213 | 4.9M (5075009 bytes) | `9235639379da75a5109dc3373abbec659ddb0aa14e02f13e72487e24fc4056a2` | OCR (scan) | complete as far as checked: front matter and contents, printed pp. 1–202 ending with §10; PDF page = printed page + 11 |
| `grant-formal-groups-genus-two.pdf` | Grant, "Formal groups in genus two", *J. reine angew. Math.* 411 (1990), 96–121 (Walter de Gruyter). Explicit equations for the Jacobian of a genus-2 curve with a rational branch point and its group law, and explicit parameters for the formal group on the kernel of reduction. Added by the lead, 2026-11-11 | 26 | 2.2M (2202483 bytes) | `7998615fe24fd0764904ade5dba38d550e1399173667ca096145b9da24a43970` | OCR (scan; ABBYY FineReader) | complete: pp. 96–121 through the references and the received dates; PDF page = printed page − 95 |
| `coleman-torsion-points-on-curves-and-padic-abelian-integrals.pdf` | Coleman, "Torsion points on curves and p-adic Abelian integrals", *Annals of Math.* (2) 121(1) (January 1985) 111–168 (received December 20, 1983; JSTOR 1971194); identified from the JSTOR cover and its first page. p-adic integration of differentials of the second kind; the addition theorem (Thm 2.9, p.129) and the torsion criterion (Prop. 3.1, p.131). Added by the lead, 2026-11-11 | 59 | 3.1M (3206404 bytes) | `3aaaef51bff6b57f5814980732934149d2794b2986d228b0cf70cae4bfd159db` | OCR (JSTOR scan; words often run together, check the page image) | complete: JSTOR cover + pp. 111–168 through the references and the received date; PDF page = printed page − 109. Every page carries a JSTOR download stamp with an IP address |
| `coleman-effective-chabauty.pdf` | Coleman, "Effective Chabauty", *Duke Math. J.* 52(3) (September 1985) 765–770 (received December 26, 1984); identified from its first page. Zeros of integrals of the first kind on residue classes (Lemma 2, p.767; Thm 4, p.768); points in one non-Weierstrass residue class are affinely independent in the Jacobian (Prop. 5, p.769). Added by the lead, 2026-11-11 | 6 | 432K (441071 bytes) | `30ba99f4d257d21c2acad74c5cb1d3e4389a56e162cb64a189b3f0390b0beb10` | OCR (scan; formulas garbled, check the page image) | complete: pp. 765–770 through the references; PDF page = printed page − 764 |
| `zassenhaus-algorithmic-algebraic-number-theory.pdf` | Pohst & Zassenhaus, *Algorithmic Algebraic Number Theory*, Encyclopedia of Mathematics and its Applications 30 (Cambridge University Press; first published 1989, reprinted 1990, 1993, first paperback edition 1997; this file is the paperback, with its preface), ISBN 0-521-59669-6 (paperback; hardback 0-521-33060-2); from the title and copyright pages. The file name puts Zassenhaus first; the title page lists M. Pohst (Düsseldorf) first. Integral bases: Ch. 4, "Embedding of commutative orders into the maximal order" (pp. 219–326), its algorithm in §4.6 "Embedding algorithm" (pp. 313–326; Step 2 is the Dedekind test), i.e. Zassenhaus's Round 2 (the name "Round 2" does not appear in the text layer). Added by the lead, 2026-11-21 | 512 | 19M (19606988 bytes) | `733ea504280626acfda618679fabc47db1d6911ca162cac6912579fd7b9523e6` | OCR (ABBYY FineReader; check formulas against the page images) | ends with the index (last entry "Zimmert, R., 366"); page-by-page completeness not checked |
| `duval-rational-puiseux-189.pdf` | Duval, "Rational Puiseux expansions", *Compositio Math.* 70(2) (1989) 119–154 (received 7 January 1988, revised 21 September 1988); NUMDAM's file (cover page, then the article); from its first pages. Places over a non-algebraically-closed field and their residue fields via rational Puiseux expansions: §3 "The places of K(C)…" (p. 128), §4 "Rational Newton algorithm" (p. 134), §5 complexity (p. 147). Added by the lead, 2026-11-21 | 37 | 2.4M (2500137 bytes) | `191c425d8587401ac781e9dceb8b6fdf40d0d2edead31b2d789c8cec911f55db` | OCR (NUMDAM digitization; formulas garbled, e.g. Σ read as `03A3`) | complete: NUMDAM cover (PDF p. 1) and pp. 119–154 through the references; PDF page = printed page − 117 |
| `walker-algebraic-curves.pdf` | Walker, *Algebraic Curves* (Springer-Verlag, New York; reprint of the 1950 Princeton University Press edition, Princeton Mathematical Series 13; ©1950, 1978), ISBN 0-387-90361-5 / 3-540-90361-5; from the title and copyright pages. Puiseux (fractional power series) expansions by the Newton polygon: Ch. IV §3 (pp. 97–105); places of a curve: Ch. IV §4 (p. 106); valuations: Ch. V §10 (p. 157). Added by the lead, 2026-11-21 | 208 | 7.2M (7521809 bytes) | `ac0ef26ac709f78e9760c0283bc49f4f063bd86875ed31d35df84132627076a4` | OCR (Acrobat Paper Capture; e.g. "Nother", "Oassification") | ends with the index (last entries "Weierstrass Gap Theorem", "zero"); page-by-page completeness not checked |

Origins of the nine files added on 2026-11-09: per the lead, they were downloaded mostly
from the publishers' sites, by the lead, on 2026-11-09; which file came from where was not
recorded. Below, a file is attributed only where the file itself shows its source; the rest are
marked "origin not recorded".

- `Serre-GoodReductionAbelian-1968.pdf`: JSTOR (stable URL https://www.jstor.org/stable/1970722;
  cover page and per-page stamps "Accessed: 09-11-2026", i.e. 2026-11-09).
- `bronstein-risch-differential-equation-on-algebraic-curve.pdf`: the publisher's file (PDF
  metadata: creator "ACM", producer "Sony Electronic Publishing Services"); consistent with the
  ACM Digital Library, but the download itself was not recorded.
- `hess-computing-riemann-roch-spaces-in-algebraic-function-fields.pdf`: the publisher's file
  (first page: "Available online at http://www.idealibrary.com", Academic Press/Elsevier's
  service; doi:10.1006/jsco.2001.0513); consistent with the publisher's site, download not recorded.
- `davenport1986.pdf`: SIAM's file, with per-page stamps "Downloaded 12/30/12 … Redistribution
  subject to SIAM license or copyright": first downloaded from SIAM on 2012-12-30, not on
  2026-11-09; how the lead obtained it: origin not recorded.
- `silverman-arithmetic-of-elliptic-curves.pdf`, `stichtenoth-algebraic-function-fields-and-codes.pdf`,
  `van-hoeij-algorithm-computing-integral-basis-in-algebraic-function-field.pdf`,
  `MILLER-DISSERTATION.pdf`, `masser-zannier-torsion-points-pells-equation-integration-in-finite-terms.pdf`:
  **origin not recorded** (nothing in the files names the site they came from; Masser–Zannier's
  pages carry a download identifier that does not name it).
- `prolegomena-to-a-middlebrow-arithmetic-of-curves-of-genus-2.pdf`: added by the lead, 2026-11-10
  (for genus-2 torsion, stage 2b); where it was obtained was not recorded.
- `rothstein-caviness-1979.pdf`: added by the lead, 2026-11-10. SIAM's file, first downloaded from SIAM
  on 2012-12-25 (its stamps), not on 2026-11-10; how the lead obtained it: origin not recorded.
- `ax1971.pdf`, `ax-i-1972.pdf`, `ax-ii-1972.pdf`, `cherry1985.pdf`, `cherry1986.pdf`,
  `singer-saunders-caviness-1985.pdf`: added by the lead, 2026-11-10 (for the special-functions
  future item, `notes/research/v2-scope.md` §8). What the files themselves show:
  - the three Ax papers are JSTOR's files (stable URLs https://www.jstor.org/stable/1970774,
    /2373569, /2373570), first downloaded on 2013-09-03 (`ax1971.pdf`) and 2014-12-12 (the two
    1972 papers), per their stamps;
  - `cherry1985.pdf` is the publisher's file (PDF metadata: creator "Elsevier"; PII
    S0747-7171(85)80037-7), download not recorded;
  - `cherry1986.pdf` and `singer-saunders-caviness-1985.pdf` are SIAM's files, first downloaded
    on 2014-11-23 and 2012-12-25 respectively, per their stamps.

  How the lead obtained them: origin not recorded.

Flags (⚑): kept local; public copies:

- **van der Put & Singer**: an authors' manuscript; the published edition is
  Grundlehren 328 (Springer, 2003), https://doi.org/10.1007/978-3-642-55750-7.
  Singer lists the manuscript on his publications page,
  https://singer.math.ncsu.edu/ms_papers.html (not reachable when checked on
  2026-10-29; listed from a search-engine snippet).
- **Richardson (1992)**: https://doi.org/10.1145/143242.143284 (ACM Digital
  Library).
- **Richardson & Fitch (1994)**: https://doi.org/10.1145/190347.190429 (ACM
  Digital Library).

## Catalogue of `~/sources-local/` (bibliographic entries)

Copyrighted sources live in `~/sources-local/` and are never committed (CLAUDE.md, "Mathematical
sources"); these tables are their record in the repository. One row per file in that directory as
of 2026-11-21 (56 files: 40 under "Books" and "Articles", and the 16 moved from `sources/` that day,
in the last table; the two Knowles papers, found untracked in the shared checkout's `sources/`,
moved here that day with the lead's approval, their rows carrying their own hashes). Details were taken from each file's first pages (title page, JSTOR or publisher
cover, copyright page), not from filenames; the van Hoeij, Trager and Siu files have no text layer
on their first page and were read from its image. DOIs were matched on Crossref
(api.crossref.org, 2026-11-21) against those details, or are printed in the file ("printed").
Hashes, page counts and text layers of the first 38 are in the "Local copies" table above (for the
festschrift and the SYMSAC abstract, in their rows). Paths are relative to `~/sources-local/`.

Three files added later on 2026-11-21 by the lead (Pohst–Zassenhaus, Duval, Walker) have rows in
the "Local copies" table and below; the counts above do not include them.

**Books**

| Authors | Title | Venue, year | DOI / link | Local path | Relevance |
|---|---|---|---|---|---|
| M. Bronstein | *Symbolic Integration I: Transcendental Functions*, 2nd ed. | Springer, Algorithms and Computation in Mathematics 1, 2005 | 10.1007/b138171 | `bronstein-symbolic-integration-i.pdf` | the transcendental algorithm: Phases 1–3, ADRs 0002–0006 |
| J. H. Davenport | *On the Integration of Algebraic Functions* | Springer, LNCS 102, 1981 | 10.1007/3-540-10290-6 | `davenport-on-the-integration-of-algebraic-functions.pdf` | algebraic case: reduction to torsion on Jacobians (v2 scope, stage 2) |
| K. O. Geddes, S. R. Czapor, G. Labahn | *Algorithms for Computer Algebra* | Kluwer, 1992 | 10.1007/b102438 | `geddes-czapor-labahn-algorithms-for-computer-algebra.pdf` | rational integration (Hermite, Rothstein–Trager; Phase 1); ADR 0025 |
| I. Kaplansky | *An Introduction to Differential Algebra* | Hermann, Paris, 1957 | none found | `kaplansky-intro-to-differential-algebra.pdf` | differential-algebra foundations (`Risch/DifferentialAlgebra/`) |
| E. R. Kolchin | *Differential Algebra and Algebraic Groups* | Academic Press, 1973 | none found | `kolchin-differential-algebra-and-algebraic-groups.pdf` | differential fields and constants (ADR 0005, ADR 0018) |
| H. Bass, P. J. Cassidy, J. Kovacic (eds.) | *Contributions to Algebra: A Collection of Papers Dedicated to Ellis Kolchin* | Academic Press, 1977 | ISBN 978-0-12-080550-1; the chapter below: 10.1016/B978-0-12-080550-1.50030-5 | `contributions-to-algebra-kolchin-bass-cassidy-1977.pdf` (423 pages, 27,339,434 bytes, SHA-256 `e371d8f90f1f5bede21720747dc804abae27a7ded84eb6f6851f15142c4bbd86`; OCR; title and copyright pages: "Edited by Hyman Bass … Phyllis J. Cassidy … Jerald Kovacic", Academic Press, ©1977) | contains M. Rosenlicht & M. F. Singer, "On elementary, generalized elementary, and Liouvillian extension fields", **pp. 329–342** (MR 0466093), **confirmed in the file**: the chapter opens on printed p. 329 (PDF p. 330) and ends on printed p. 342 (PDF p. 343; the next paper starts on p. 343); the contributors' list gives "Maxwell Rosenlicht (329)". Generalized elementary and Liouvillian extensions |
| C. Raab, M. F. Singer (eds.) | *Integration in Finite Terms: Fundamental Sources* | Springer, Texts & Monographs in Symbolic Computation, 2022 | 10.1007/978-3-030-98767-1 (printed) | `raab-singer-integration-in-finite-terms-fundamental-sources.pdf` | Liouville's theorem and its history, generalized elementary functions; structure-theorem scoping |
| J. F. Ritt | *Integration in Finite Terms: Liouville's Theory of Elementary Methods* | Columbia University Press, 1948 | 10.7312/ritt91596 | `ritt-integration-in-finite-terms.pdf` | classical Liouville theory (ADR 0037 review, R1) |
| M. van der Put, M. F. Singer | *Galois Theory of Linear Differential Equations* (authors' manuscript, July 2002) | published as Grundlehren 328, Springer, 2003 | 10.1007/978-3-642-55750-7 (the book) | `van-der-put-singer-galois-theory-of-linear-differential-equations.pdf` | differential Galois theory, Liouvillian extensions (ADR 0005) |
| J. H. Silverman | *The Arithmetic of Elliptic Curves*, 2nd ed., GTM 106 | Springer, 2009 | 10.1007/978-0-387-09494-6 (printed) | `silverman-arithmetic-of-elliptic-curves.pdf` | genus-1 torsion by reduction (ADR 0020; algebraic stage 2) |
| H. Stichtenoth | *Algebraic Function Fields and Codes*, 2nd ed., GTM 254 | Springer, 2009 | 10.1007/978-3-540-76878-4 | `stichtenoth-algebraic-function-fields-and-codes.pdf` | function fields, places, divisors (algebraic stage 2) |
| J. W. S. Cassels, E. V. Flynn | *Prolegomena to a Middlebrow Arithmetic of Curves of Genus 2*, LMS Lecture Note Series 230 | Cambridge University Press, 1996 | 10.1017/CBO9780511526084 | `prolegomena-to-a-middlebrow-arithmetic-of-curves-of-genus-2.pdf` | genus-2 Jacobians and torsion (stage 2b, ADR 0027) |
| D. Mumford | *Tata Lectures on Theta I* | Birkhäuser, Modern Birkhäuser Classics, 2007 (reprint of the 1983 ed., Progress in Math. 28) | 10.1007/978-0-8176-4577-9 | `mumford-theta-i.pdf` | theta functions, Jacobians (ADR 0023, ADR 0027 K6) |
| D. Mumford | *Tata Lectures on Theta II* | Birkhäuser, Modern Birkhäuser Classics, 2007 (reprint of the 1984 ed., Progress in Math. 43) | 10.1007/978-0-8176-4578-6 | `mumford-theta-ii.pdf` | Jacobian theta functions (ADR 0023, ADR 0027 K6) |
| D. Mumford | *Tata Lectures on Theta III* | Birkhäuser, Modern Birkhäuser Classics, 2007 (reprint of the 1991 ed., Progress in Math. 97) | 10.1007/978-0-8176-4579-3 (Crossref lists it with year 1991) | `mumford-theta-iii.pdf` | algebraic theta functions (ADR 0023, ADR 0027 K6) |
| B. L. Miller | *On the Integration of Elementary Functions: Computing the Logarithmic Part* (PhD dissertation) | Texas Tech University, 2012 | none found | `MILLER-DISSERTATION.pdf` | the logarithmic part in the algebraic case (stage 2 scoping) |
| M. Pohst, H. Zassenhaus | *Algorithmic Algebraic Number Theory*, Encyclopedia of Mathematics and its Applications 30 | Cambridge University Press, 1989 (this file: the 1997 paperback) | 10.1017/CBO9780511661952 | `zassenhaus-algorithmic-algebraic-number-theory.pdf` | Round 2 integral bases (§4.6, the embedding algorithm with the Dedekind test): integral bases on general curves |
| R. J. Walker | *Algebraic Curves* | Springer, 1978 (reprint of Princeton University Press, 1950) | 10.1007/978-1-4612-6323-4 | `walker-algebraic-curves.pdf` | Puiseux expansions by the Newton polygon and places of a curve (Ch. IV §§3–4): places on general curves |

**Articles**

| Authors | Title | Venue, year | DOI / link | Local path | Relevance |
|---|---|---|---|---|---|
| R. H. Risch | Algebraic properties of the elementary functions of analysis | *Amer. J. Math.* 101(4), 743–759, 1979 | 10.2307/2373917 | `Risch-AlgebraicPropertiesElementary-1979.pdf` | Risch's structure theorem (ADR 0006) |
| M. Rothstein, B. F. Caviness | A structure theorem for exponential and primitive functions | *SIAM J. Comput.* 8(3), 357–367, 1979 | 10.1137/0208028 | `rothstein-caviness-1979.pdf` | structure theorems, tower check (ADR 0006) |
| M. Bronstein | Integration of elementary functions | *J. Symbolic Comput.* 9, 117–173, 1990 | 10.1016/S0747-7171(08)80027-2 | `bronstein-1990.pdf` | the mixed algebraic/transcendental case; tower construction |
| M. Bronstein | Structure theorems for parallel integration | *J. Symbolic Comput.* 42, 757–769, 2007 | 10.1016/j.jsc.2007.04.003 (printed) | `bronstein-2007-parallel.pdf` | structure theorems for general derivations; R1 (parametric log-derivatives) |
| M. Bronstein | The Risch differential equation on an algebraic curve | *ISSAC '91* (ACM), 241–246, 1991 | 10.1145/120694.120731 | `bronstein-risch-differential-equation-on-algebraic-curve.pdf` | the RDE over algebraic extensions (algebraic case) |
| J. H. Davenport | The Risch differential equation problem | *SIAM J. Comput.* 15(4), 903–918, 1986 | 10.1137/0215063 | `davenport1986.pdf` | the RDE (algebraic case) |
| F. Hess | Computing Riemann–Roch spaces in algebraic function fields and related topics | *J. Symbolic Comput.* 33, 425–445, 2002 | 10.1006/jsco.2001.0513 (printed) | `hess-computing-riemann-roch-spaces-in-algebraic-function-fields.pdf` | Riemann–Roch spaces, divisors (ADR 0029) |
| M. van Hoeij | An algorithm for computing an integral basis in an algebraic function field | *J. Symbolic Comput.* 18, 353–363, 1994 | 10.1006/jsco.1994.1051 | `van-hoeij-algorithm-computing-integral-basis-in-algebraic-function-field.pdf` | integral bases (ADR 0025) |
| D. Masser, U. Zannier | Torsion points, Pell's equation, and integration in elementary terms | *Acta Math.* 225, 227–312, 2020 | 10.4310/ACTA.2020.v225.n2.a2 (printed) | `masser-zannier-torsion-points-pells-equation-integration-in-finite-terms.pdf` | torsion in families and the algebraic case's decidability (v2 scope) |
| J.-P. Serre, J. Tate | Good reduction of abelian varieties | *Ann. of Math.* 88(3), 492–517, 1968 | 10.2307/1970722 | `Serre-GoodReductionAbelian-1968.pdf` | reduction mod p for torsion bounds (stages 2 and 2b) |
| D. Grant | Formal groups in genus two | *J. reine angew. Math.* 411, 96–121, 1990 | 10.1515/crll.1990.411.96 | `grant-formal-groups-genus-two.pdf` | genus-2 group law and formal group (ADRs 0025, 0027) |
| R. F. Coleman | Torsion points on curves and p-adic Abelian integrals | *Ann. of Math.* 121(1), 111–168, 1985 | 10.2307/1971194 | `coleman-torsion-points-on-curves-and-padic-abelian-integrals.pdf` | torsion points on curves (ADR 0023 review, ADR 0027) |
| R. F. Coleman | Effective Chabauty | *Duke Math. J.* 52(3), 765–770, 1985 | 10.1215/S0012-7094-85-05240-8 | `coleman-effective-chabauty.pdf` | points in residue classes (ADR 0027) |
| D. Richardson | The elementary constant problem | *ISSAC '92* (ACM), 108–116, 1992 | 10.1145/143242.143284 | `richardson-elementary-constant-problem.pdf` | the constant problem, zero recognition (ADR 0026) |
| D. Richardson, J. Fitch | The identity problem for elementary functions and constants | *ISSAC '94* (ACM), 285–290, 1994 | 10.1145/190347.190429 | `richardson-fitch-the-identity-problem-for-elementary-functions-and-constants.pdf` | the identity problem for constants (ADR 0026) |
| J. Ax | On Schanuel's conjectures | *Ann. of Math.* 93(2), 252–268, 1971 | 10.2307/1970774 | `ax1971.pdf` | Ax–Schanuel; special-function layer (`notes/research/v2-scope.md` §8) |
| J. Ax | Some topics in differential algebraic geometry I: Analytic subgroups of algebraic groups | *Amer. J. Math.* 94(4), 1195–1204, 1972 | 10.2307/2373569 | `ax-i-1972.pdf` | Ax–Schanuel for algebraic groups; special-function layer |
| J. Ax | Some topics in differential algebraic geometry II: On the zeros of theta functions | *Amer. J. Math.* 94(4), 1205–1213, 1972 | 10.2307/2373570 | `ax-ii-1972.pdf` | zeros of theta functions; special-function layer |
| G. W. Cherry | Integration in finite terms with special functions: the error function | *J. Symbolic Comput.* 1, 283–302, 1985 | 10.1016/S0747-7171(85)80037-7 | `cherry1985.pdf` | erf decision procedure, special-function layer |
| P. H. Knowles | Integration of a class of transcendental Liouvillian functions with error-functions, Part I | *J. Symbolic Comput.* 13, 525–543, 1992 (received 16 May 1988) | 10.1016/S0747-7171(10)80010-0 | `knowles-1992.pdf` (19 pages, 1,133,307 bytes, SHA-256 `b5b55494aaa8e5b2971f694dbbdf33ab74584299e42bc2f1a36b0212e76769cb`; the publisher's file, text layer) | erf integration of Liouvillian functions (extends Cherry 1985), special-function layer |
| P. H. Knowles | Integration of a class of transcendental Liouvillian functions with error-functions, Part II | *J. Symbolic Comput.* 16, 227–241, 1993, ©1993 Academic Press (received 23 July 1990; pages as printed on its first page; Crossref lists 227–239) | 10.1006/jsco.1993.1042 | `knowles-1993.pdf` (13 pages, 398,015 bytes, SHA-256 `11ebb465f923ddd090d379ff4894f17ca651ce3e4c6f406c5992bfa2714d6dda`; image-only scan, read from the page images; **probably incomplete**: it ends at printed p. 239 after a worked example, with no conclusion or references, while its first page prints pp. 227–241. Per the lead's check (2026-11-21), the next article in the issue starts at p. 243, the ScienceDirect PDF itself ends at p. 239, and Beebe's bibliography lists pp. 227–242 with his own "??"; so pp. 240–241 are probably missing from the digitization, not certainly. A print copy would settle it) | erf integration, a larger integrand class than Part I; special-function layer |
| G. W. Cherry | Integration in finite terms with special functions: the logarithmic integral | *SIAM J. Comput.* 15(1), 1–21, 1986 | 10.1137/0215001 | `cherry1986.pdf` | li decision procedure, special-function layer |
| M. F. Singer, B. D. Saunders, B. F. Caviness | An extension of Liouville's theorem on integration in finite terms | *SIAM J. Comput.* 14(4), 966–990, 1985 | 10.1137/0214069 | `singer-saunders-caviness-1985.pdf` | Liouville's theorem for EL-elementary extensions; special-function layer |
| M. F. Singer, B. D. Saunders, B. F. Caviness | An extension of Liouville's theorem on integration in finite terms (2-page extended abstract) | *Proceedings of the 1981 ACM Symposium on Symbolic and Algebraic Computation* (SYMSAC '81), pp. 23–24, ©1981 ACM (ISBN 0-89791-047-8), 1981 | 10.1145/800206.806366 | `singer-saunders-caviness-1981-symsac-abstract.pdf` (2 pages, 126,922 bytes, SHA-256 `c64e3e6089284c807014b9644debc69ae69352a56d145fbf81592739c1a2e4b0`; typeset) | the announcement of the 1985 SIAM paper above: **a different publication**, not a copy of it (the SIAM paper cites it as "Proc. 1981 ACM Symposium on Symbolic and Algebraic Computation"); special-function layer |
| D. Duval | Rational Puiseux expansions | *Compositio Math.* 70(2), 119–154, 1989 | none found on Crossref; http://www.numdam.org/item?id=CM_1989__70_2_119_0 (printed) | `duval-rational-puiseux-189.pdf` | rational Puiseux expansions (rational Newton algorithm): places and their residue fields on general curves |

The SYMSAC '81 abstract was kept untracked in the shared checkout as
`sources/singer-saunders-caviness-1986.pdf` (never committed; "1986" was wrong, its footer prints
1981) until the lead moved it to `~/sources-local/` on 2026-11-21.

**Moved from `sources/` on 2026-11-21** (committed until then; removed from `main` with the lead's
approval, history rewrite pending: `notes/pre-release-plan.md`). "Access" is where the file came
from, as recorded when it was committed.

| Authors | Title | Venue, year | DOI / link | Local path (SHA-256, first 16; access) | Relevance |
|---|---|---|---|---|---|
| R. H. Risch | The problem of integration in finite terms | *Trans. Amer. Math. Soc.* 139, 167–189, 1969 | 10.1090/S0002-9947-1969-0237477-8 (JSTOR 1995313) | `risch1969.pdf` (`81633144da8a7e42`; JSTOR scan via a university course mirror) | the transcendental algorithm and the definition of "elementary" |
| R. H. Risch | The solution of the problem of integration in finite terms | *Bull. Amer. Math. Soc.* 76, 605–608, 1970 | 10.1090/S0002-9904-1970-12454-5 | `risch1970.pdf` (`6da7669ad5bc3f92`; Project Euclid via the Wayback Machine) | the algebraic case's reduction to torsion on Jacobians (announcement) |
| M. Rosenlicht | Integration in finite terms | *Amer. Math. Monthly* 79(9), 963–972, 1972 | 10.1080/00029890.1972.11993166 | `rosenlicht1972.pdf` (`e70e9a2229c53dfb`; JSTOR scan via a university course mirror) | short algebraic proof of Liouville's theorem |
| M. Rosenlicht | On Liouville's theory of elementary functions | *Pacific J. Math.* 65(2), 485–492, 1976 | 10.2140/pjm.1976.65.485 | `rosenlicht-1976.pdf` (`4eab8f4409ed6dc1`; Project Euclid, free to read, downloaded by the lead 2026-11-06) | Liouville's theorem via Ax (Bronstein SI-I's [81]; `notes/research/rosenlicht-1976-read.md`) |
| E. A. Marchisotto, G.-A. Zakeri | An invitation to integration in finite terms | *College Math. J.* 25(4), 295–308, 1994 | 10.1080/07468342.1994.11973625 (JSTOR 2687614) | `marchisotto.pdf` (`404aea3e253c5d35`; JSTOR scan) | expository survey of Liouville's theory |
| B. M. Trager | Integration of Algebraic Functions (PhD thesis; © Barry M. Trager 1984, permission granted to MIT only) | MIT, EECS, September 1984 | https://dspace.mit.edu/handle/1721.1/15391 | `trager1984-thesis.pdf` (`4c10be28ab12e363`; MIT DSpace via the Wayback Machine) | the canonical source for the algebraic case |
| M. Bronstein | Symbolic Integration Tutorial | ISSAC '98 tutorial, Rostock (August 1998), and Differential Algebra Workshop, Rutgers (November 2000) | https://www.math.kobe-u.ac.jp/HOME/taka/2007/knx/bronstein-tutorial-issac98.pdf (mirror at Kobe) | `bronstein1998-tutorial.pdf` (`4649561e036fc87a`; the Kobe mirror) | map of the whole algorithm (rational, algebraic, transcendental) |
| M. Kauers | Integration of algebraic functions: a simple heuristic for finding the logarithmic part | *ISSAC '08* (ACM), 133–140, 2008 | 10.1145/1390768.1390789 | `kauers2008.pdf` (`45c11678ce5df4ab`; RISC Linz preprint) | the logarithmic part in the algebraic case |
| C. G. Raab | Generalization of Risch's algorithm to special functions | arXiv preprint, 2013 (arXiv's non-exclusive licence) | https://arxiv.org/abs/1305.1481 | `raab2013.pdf` (`158a9683da130893`; arXiv) | Risch's algorithm extended to special functions |
| W. Hebisch | Symbolic integration in the spirit of Liouville, Abel and Lie | arXiv preprint, 2021 (arXiv's non-exclusive licence) | https://arxiv.org/abs/2104.06226 | `hebisch2021.pdf` (`dc02007d66a874ab`; arXiv, v3) | integration in finite terms, Lie-theoretic view |
| A. Khovanskii | Integrability in finite terms and actions of Lie groups | arXiv preprint, 2018 (arXiv's non-exclusive licence) | https://arxiv.org/abs/1808.06326 | `lie2018.pdf` (`3743cb318d788e3b`; arXiv) | Liouville's theorem and differential Galois groups |
| B. Conrad | Impossibility theorems for elementary integration | author's notes (no licence stated) | https://math.stanford.edu/~conrad/papers/elemint.pdf | `conrad-elemint.pdf` (`d9947faa2431d772`; author's page) | expository proof of Liouville's theorem |
| R. C. Churchill | Liouville's theorem on integration in terms of elementary functions | notes for the Kolchin Seminar on Differential Algebra, CUNY, September 2006 (no licence stated) | https://ksda.ccny.cuny.edu/PostedPapers/liouv06.pdf | `churchill2006.pdf` (`0a32dd57010a3e73`; author's notes) | expository proof of Liouville's theorem |
| Siu Man-Keung | Integration in finite terms: from Liouville's work to the calculus classroom of today | in R. Calinger (ed.), *Vita Mathematica: Historical Research and Integration with Teaching*, MAA, 1996, pp. 321–330 | none found | `hku1996-integration-finite-terms.pdf` (`b4dc17a5256a2d43`; HKU scan) | historical survey |
| R. Xu, L. Li, B. Zhan | Verified interactive computation of definite integrals | LNCS (Springer), 485–503, 2021 | 10.1007/978-3-030-79876-5_28 | `xu2021-verified-integrals.pdf` (`0044843d74ce9b50`; authors' copy) | verified integration in a proof assistant (related work) |
| J. H. Davenport | Complexity of integration, special values, and recent developments (talk slides) | ICMS 2016, Berlin, 2016 (the paper: LNCS 9725) | the paper: 10.1007/978-3-319-42432-3_62 | `davenport2016.pdf` (`15bdee2e86198d7d`; the slides) | complexity of integration, overview |

## Notes on individual files

These files are in `~/sources-local/` (moved from `sources/` on 2026-11-21).

- **`rosenlicht-1976.pdf`** is a scan (8 pages, ABBYY FineReader; PDF page *i* is printed page
  484 + *i*); **the OCR layer is unusable for formulas** (e.g. `ν₀` as "y<»"), so check formulas
  against the page images.
- **`risch1969.pdf`** is the full Transactions paper (pp. 167–189), scanned
  from JSTOR. It is the primary source for the transcendental algorithm and
  for the precise definition of "elementary".
- **`risch1970.pdf`** is the four-page Bulletin announcement. It states the
  algebraic-case reduction to torsion bounds on Jacobians — the part that is
  still not fully effective in practice.
- **`rosenlicht1972.pdf`** is the clearest short algebraic proof of Liouville's
  theorem. Start here if you want the mathematical core without the algorithm.
- **`bronstein1998-tutorial.pdf`** is a compact map of the whole algorithm:
  rational functions → algebraic functions → transcendental functions, with
  the Hermite/Rothstein–Trager/Risch steps named.
- **`trager1984-thesis.pdf`** is the canonical source for the algebraic case.
- **`marchisotto.pdf`** is a JSTOR scan that may include surrounding issue
  pages; the article itself is pp. 295–308.
- **`siu1996`** is a 10-page scanned article; the local file is image-only,
  so it is not text-searchable.

## Paywalled / not downloaded

These are essential but not open access. Use a library or the publisher's
DOI link.

| Work | DOI / identifier |
|---|---|
| Bronstein, *Symbolic Integration I*, 2nd ed. (Springer, 2005) — local copy, see above | `10.1007/b138171` |
| Davenport, *On the Integration of Algebraic Functions* (LNCS 102) — local copy, see above | `10.1007/3-540-10290-6` |
| Ritt, *Integration in Finite Terms* (Columbia, 1948) — local copy, see above | `10.7312/ritt91596` |
| Risch, *Algebraic properties of the elementary functions of analysis* (1979) — local copy, see above | `10.2307/2373917` |
| Raab & Singer (eds.), *Integration in Finite Terms: Fundamental Sources* (2022) — local copy, see above | `10.1007/978-3-030-98767-1` |
| Kolchin, *Differential Algebra and Algebraic Groups* (1973) — local copy, see above | book |
| Kaplansky, *An Introduction to Differential Algebra* (1957) — local copy, see above | book |
| van der Put & Singer, *Galois Theory of Linear Differential Equations* (2003) — local copy is the 2002 manuscript, see above | `10.1007/978-3-642-55750-7` |
| Richardson, *The elementary constant problem* (ISSAC '92) — local copy, see above | `10.1145/143242.143284` |
| Richardson & Fitch, *The identity problem for elementary functions and constants* (ISSAC '94) — local copy, see above | `10.1145/190347.190429` |
| Geddes, Czapor & Labahn, *Algorithms for Computer Algebra* (1992) — local copy, see above | book |
| Bronstein, *Integration of elementary functions* (JSC 9, 1990) — local copy, see above | `10.1016/S0747-7171(08)80027-2` (from the PII in the PDF's metadata; not printed on the page) |
| Bronstein, *Structure theorems for parallel integration* (JSC 42, 2007) — local copy, see above | `10.1016/j.jsc.2007.04.003` (printed on p.757) |

## Re-downloading

The original URLs are recorded in `../bibliography/references.bib` (`url`,
`doi`, and `file` fields) and in the project log. Some hosts (AMS, MIT DSpace,
Project Euclid) block automated requests; use a browser or a library proxy if
a link stops working. The Wayback Machine is a reliable fallback for the
classic scans.
