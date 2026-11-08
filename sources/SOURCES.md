# Source archive

Local PDFs used to ground the project. All files are for private research
use; copyright remains with the original publishers. Paywalled works are
listed at the bottom and are **not** included.

Generated 2026-10-29.

| File | Work | Access | Size | SHA-256 (first 16) |
|---|---|---|---|---|
| `risch1969.pdf` | Risch, *The problem of integration in finite terms* (1969) | JSTOR/AMS scan via a university course mirror | 496K | `81633144da8a7e42` |
| `risch1970.pdf` | Risch, *The solution of the problem of integration in finite terms* (1970) | Project Euclid, via Wayback Machine | 456K | `6da7669ad5bc3f92` |
| `rosenlicht1972.pdf` | Rosenlicht, *Integration in finite terms* (1972) | JSTOR scan via a university course mirror | 276K | `e70e9a2229c53dfb` |
| `rosenlicht-1976.pdf` | Rosenlicht, *On Liouville's theory of elementary functions*, Pacific J. Math. 65 (1976), no. 2, pp.485–492 (complete article, references included; Bronstein SI-I's [81]). Scan: 8 pages, ABBYY FineReader (PDF metadata: created 2004); PDF page *i* is printed page 484 + *i*; **the OCR layer is unusable for formulas** (e.g. `ν₀` as "y<»"), so check formulas against the page images. Full SHA-256 `4eab8f4409ed6dc18aa616bf8274b1f5d89981e6f804adb56552b45d718a7a7c`. Read: `notes/research/rosenlicht-1976-read.md` | Project Euclid, open access (marked "Open Access" on the article page, per the lead), https://projecteuclid.org/journals/pacific-journal-of-mathematics/volume-65/issue-2/On-Liouvilles-theory-of-elementary-functions/pjm/1102866806.full (downloaded by the lead, 2026-11-06) | 916K (938079 bytes) | `4eab8f4409ed6dc1` |
| `bronstein1998-tutorial.pdf` | Bronstein, *Symbolic Integration Tutorial* (1998/2000) | Author's tutorial, mirrored at Kobe | 256K | `4649561e036fc87a` |
| `trager1984-thesis.pdf` | Trager, *On the Integration of Algebraic Functions* (1984) | MIT DSpace, via Wayback Machine | 5.5M | `4c10be28ab12e363` |
| `raab2013.pdf` | Raab, *Generalization of Risch's Algorithm to Special Functions* (2013) | arXiv:1305.1481 | 188K | `158a9683da130893` |
| `kauers2008.pdf` | Kauers, *Integration of Algebraic Functions: A Simple Heuristic...* (2008) | RISC Linz preprint | 176K | `45c11678ce5df4ab` |
| `chen2022-stability.pdf` | Chen, *Stability Problems in Symbolic Integration* (2022) | arXiv:2202.06305 | 208K | `97942ae125b463ac` |
| `hebisch2021.pdf` | Hebisch, *Symbolic integration in the spirit of Liouville, Abel and Lie* (2021) | arXiv:2104.06226 | 148K | `dc02007d66a874ab` |
| `arxiv2510.pdf` | Jaoui & Kirby, *Integration in finite terms and exponentially algebraic functions* (2025) | arXiv:2510.26248, CC BY 4.0 | 684K | `d1ce410c05dc6ad9` |
| `khovanskii` → `lie2018.pdf` | Khovanskii, *Integrability in finite terms and actions of Lie groups* (2018) | arXiv:1808.06326 | 156K | `3743cb318d788e3b` |
| `marchisotto.pdf` | Marchisotto & Zakeri, *An Invitation to Integration in Finite Terms* (1994) | JSTOR scan | 3.4M | `404aea3e253c5d35` |
| `conrad-elemint.pdf` | Conrad, *Impossibility theorems for elementary integration* | Author's notes, Stanford | 312K | `d9947faa2431d772` |
| `churchill2006.pdf` | Churchill, *Liouville's Theorem on Integration in Terms of Elementary Functions* (2006) | Author's notes, CUNY | 212K | `0a32dd57010a3e73` |
| `siu1996` → `hku1996-integration-finite-terms.pdf` | Siu, *Integration in Finite Terms: From Liouville's Work to the Calculus Classroom of Today* (1996) | HKU scan | 2.6M | `b4dc17a5256a2d43` |
| `xu2021-verified-integrals.pdf` | Xu, Li & Zhan, *Verified Interactive Computation of Definite Integrals* (2021) | Author's copy (published version: DOI `10.1007/978-3-030-79876-5_28`) | 520K | `0044843d74ce9b50` |
| `davenport2016.pdf` | Davenport, *Complexity of Integration, Special Values, and Recent Developments* (2016) | ICMS 2016 slides | 220K | `15bdee2e86198d7d` |
| `du-gao-li-li-complete-reduction-for-derivatives-in-a-primitive-tower.pdf` | Du, Gao, Li & Li, *Complete Reduction for Derivatives in a Primitive Tower* (2025), arXiv:2510.13456v1 preprint of the ISSAC '25 paper. © the authors; licensed CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), redistributed unmodified | arXiv:2510.13456 | 704K | `45d86735409ec2e9` |
| `sympy-1.14.0-test_rationaltools.py` | SymPy 1.14.0, `sympy/integrals/tests/test_rationaltools.py` (tests of `ratint`); source of about 10 corpus integrands (task 11) | Copied 2026-10-29 from the `sympy==1.14.0` wheel from PyPI (installed in `~/venvs/risch`); SHA-256 matches the wheel's `RECORD`. © 2006-2023 SymPy Development Team, 3-clause BSD licence; redistributed unmodified with its licence, `sympy-1.14.0-LICENSE.txt` | 6K | `ed088f9e905797b9` |
| `sympy-1.14.0-LICENSE.txt` | The SymPy licence (3-clause BSD) accompanying the file above | From the same wheel (`sympy-1.14.0.dist-info/licenses/LICENSE`) | 8K (7885 bytes) | `07a5e9819f727b49` |

## Local copies (not committed)

These files are on the maintainer's machine in `~/sources-local/`, outside
any checkout, so sessions working in worktrees can read them; they are **not**
redistributed with the repository. They moved there from `sources/` on
2026-11-08 (each SHA-256 below re-checked after the move); their old
`sources/` paths stay in `.gitignore` as a guard against committing a copy. Identification is from each file's title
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

## Notes on individual files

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
