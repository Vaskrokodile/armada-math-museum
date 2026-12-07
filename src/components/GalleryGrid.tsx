import { MagnifyingGlass } from "@phosphor-icons/react";
import type { Exhibit, WingName } from "../types/exhibit";
import { ExhibitCard } from "./ExhibitCard";

export type StatusFilter = "all" | "merged" | "open_pr" | "claimed" | "unclaimed";

const WINGS: Array<"All Wings" | WingName> = [
  "All Wings",
  "Millennium & Physics",
  "Combinatorics & Geometry",
  "Number Theory & OEIS",
  "Graph Theory & Ramsey",
  "Analysis & Algebra",
  "Complexity & Logic",
];

interface GalleryGridProps {
  exhibits: Exhibit[];
  allExhibitsCount: number;
  counts: {
    merged: number;
    open_pr: number;
    claimed: number;
    unclaimed: number;
  };
  wingFilter: "All Wings" | WingName;
  onWingChange: (wing: "All Wings" | WingName) => void;
  statusFilter: StatusFilter;
  onStatusChange: (st: StatusFilter) => void;
  query: string;
  onQueryChange: (q: string) => void;
  onSelectExhibit: (slug: string) => void;
}

export function GalleryGrid({
  exhibits,
  allExhibitsCount,
  counts,
  wingFilter,
  onWingChange,
  statusFilter,
  onStatusChange,
  query,
  onQueryChange,
  onSelectExhibit,
}: GalleryGridProps) {
  const statusButtons: Array<{ key: StatusFilter; label: string; count: number }> = [
    { key: "all", label: "All Solved", count: allExhibitsCount },
    { key: "merged", label: "Merged & Credited", count: counts.merged },
    { key: "open_pr", label: "Open PR", count: counts.open_pr },
    { key: "claimed", label: "Claimed Elsewhere", count: counts.claimed },
    { key: "unclaimed", label: "Unclaimed Archive", count: counts.unclaimed },
  ];

  return (
    <section id="gallery-controls" className="mx-auto max-w-[1400px] px-6 sm:px-10 py-14">
      <div className="border-t border-[#111111] pt-6 pb-8">
        <div className="flex flex-col md:flex-row md:items-end justify-between gap-6">
          <div>
            <h2 className="text-2xl sm:text-3xl font-normal tracking-[-0.025em] text-[#111111]">
              Exhibition Catalog
            </h2>
            <p className="mt-1.5 text-sm text-[#525252]">
              Select any sculpture plate to inspect the interactive 3D representation, formal equation, and Lean 4 proof.
            </p>
          </div>

          <div className="w-full md:w-72">
            <label htmlFor="museum-search" className="block text-[11px] font-medium text-[#525252] mb-1">
              Search theorem, OEIS code, or conjecture
            </label>
            <div className="relative">
              <MagnifyingGlass
                size={15}
                className="pointer-events-none absolute left-0 top-1/2 -translate-y-1/2 text-[#525252]"
              />
              <input
                id="museum-search"
                type="search"
                value={query}
                onChange={(e) => onQueryChange(e.target.value)}
                placeholder="Yang-Mills, A131012, Weighing..."
                className="w-full border-b border-[#111111]/30 bg-transparent py-2 pl-6 pr-2 text-sm text-[#111111] placeholder:text-[#A3A3A3] focus:border-[#111111] focus:outline-none"
              />
            </div>
          </div>
        </div>

        <div className="mt-8 flex flex-wrap items-center gap-x-6 gap-y-2 border-y border-[#E2E2DF] py-3.5">
          {statusButtons.map((btn) => (
            <button
              key={btn.key}
              type="button"
              onClick={() => onStatusChange(btn.key)}
              className={`pb-0.5 text-xs font-medium transition-colors whitespace-nowrap ${
                statusFilter === btn.key
                  ? "text-[#111111] border-b-2 border-[#111111]"
                  : "text-[#666666] hover:text-[#111111]"
              }`}
            >
              {btn.label} <span className="font-mono text-[11px] text-[#737373]">({btn.count})</span>
            </button>
          ))}
        </div>

        <div className="mt-3 flex flex-wrap items-center gap-x-5 gap-y-2">
          {WINGS.map((w) => (
            <button
              key={w}
              type="button"
              onClick={() => onWingChange(w)}
              className={`text-xs transition-colors whitespace-nowrap ${
                wingFilter === w
                  ? "font-medium text-[#D9381E]"
                  : "text-[#666666] hover:text-[#111111]"
              }`}
            >
              {w}
            </button>
          ))}
        </div>
      </div>

      {exhibits.length === 0 ? (
        <div className="my-12 border border-[#E2E2DF] bg-[#FAFAFA] p-12 text-center">
          <p className="text-base font-medium text-[#111111]">No exhibits match the current filter.</p>
          <p className="mt-1 text-sm text-[#525252]">Clear your search or return to All Solved.</p>
          <button
            type="button"
            onClick={() => {
              onWingChange("All Wings");
              onStatusChange("all");
              onQueryChange("");
            }}
            className="mt-5 bg-[#111111] px-4 py-2 text-xs font-medium text-white hover:bg-[#D9381E] transition-colors"
          >
            Reset Filters
          </button>
        </div>
      ) : (
        <div className="mt-4 grid grid-cols-1 sm:grid-cols-2 lg:grid-cols-3 xl:grid-cols-4 gap-x-8 gap-y-12">
          {exhibits.map((ex) => (
            <ExhibitCard key={ex.id} exhibit={ex} onSelect={onSelectExhibit} />
          ))}
        </div>
      )}
    </section>
  );
}
