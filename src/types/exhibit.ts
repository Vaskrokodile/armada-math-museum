export type ExhibitStatus = "merged" | "open_pr" | "superseded" | "archived";

export type WingName =
  | "Millennium & Physics"
  | "Combinatorics & Geometry"
  | "Number Theory & OEIS"
  | "Graph Theory & Ramsey"
  | "Analysis & Algebra"
  | "Complexity & Logic";

export type SculptureFamily =
  | "yang-mills-gauge"
  | "weighing-matrix"
  | "projective-incidence"
  | "affine-plane-design"
  | "prime-helix"
  | "digit-automaton"
  | "sequence-wave"
  | "graph-polyhedron"
  | "kakeya-needle"
  | "harmonic-saddle"
  | "hyperbolic-tiling"
  | "complexity-circuit"
  | "inscribed-manifold"
  | "diophantine-lattice"
  | "combinatorial-simplicial"
  | "spectral-torus";

export interface ExhibitSculptureSpec {
  family: SculptureFamily;
  seed: number;
  params: {
    complexity: number;
    symmetry: number;
    accentShift: number;
  };
  caption: string;
}

export interface Exhibit {
  id: string;
  slug: string;
  catalogNumber: string;
  filename: string;
  baseId: string;
  isReduction: boolean;
  title: string;
  wing: WingName;
  fields: string[];
  source: string;
  sourceUrl: string;
  status: ExhibitStatus;
  claimedElsewhere: boolean;
  prNumber: number | null;
  prUrl: string | null;
  mergedAt: string | null;
  fileBytes: number;
  lineCount: number;
  equationLatex: string;
  leanSignature: string;
  problemDescription: string;
  resultDescription: string;
  sculpture: ExhibitSculptureSpec;
  imagePath: string;
  proofPath: string;
}
