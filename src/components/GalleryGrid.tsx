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
    <section id="gallery-controls" className="mx-auto max-w-[1400px] px-5 sm:px-8 py-12">
      <div className="flex flex-col gap-6 border-b border-white/8 pb-8">
        <div className="flex flex-col md:flex-row md:items-end justify-between gap-4">
          <div>
            <h2 className="text-2xl sm:text-3xl font-semibold tracking-tight text-[#F2F5FA]">
              Curated Theorem Collection
            </h2>
            <p className="mt-1.5 text-sm text-[#9AA4B4]">
              Click any sculpture plate to open its interactive 3D exhibition room, formal equation, and Lean 4 proof.
            </p>
          </div>

          <div className="w-full md:w-80">
            <label htmlFor="museum-search" className="block text-xs font-medium text-[#9AA4B4] mb-1.5">
              Search theorem, OEIS code, or problem
            </label>
            <div className="relative">
              <MagnifyingGlass
                size={16}
                className="pointer-events-none absolute left-3 top-1/2 -translate-y-1/2 text-[#9AA4B4]"
              />
              <input
                id="museum-search"
                type="search"
                value={query}
                onChange={(e) => onQueryChange(e.target.value)}
                placeholder="e.g. Yang-Mills, A131012, Weighing..."
                className="w-full rounded-[2px] border border-white/15 bg-[#10141C] py-2 pl-9 pr-3 text-sm text-[#F2F5FA] placeholder:text-[#64748B] focus:border-[#3B82F6] focus:outline-none"
              />
            </div>
          </div>
        </div>

        <div className="flex flex-wrap items-center gap-2">
          {statusButtons.map((btn) => (
            <button
              key={btn.key}
              type="button"
              onClick={() => onStatusChange(btn.key)}
              className={`rounded-full border px-3.5 py-1.5 text-xs font-medium transition-colors whitespace-nowrap ${
                statusFilter === btn.key
                  ? "border-[#3B82F6] bg-[#3B82F6] text-[#FFFFFF]"
                  : "border-white/12 bg-[#10141C] text-[#9AA4B4] hover:border-white/30 hover:text-[#F2F5FA]"
              }`}
            >
              {btn.label} ({btn.count})
            </button>
          ))}
        </div>

        <div className="flex flex-wrap items-center gap-2">
          {WINGS.map((w) => (
            <button
              key={w}
              type="button"
              onClick={() => onWingChange(w)}
              className={`rounded-full border px-3 py-1 text-xs font-medium transition-colors whitespace-nowrap ${
                wingFilter === w
                  ? "border-[#60A5FA]/70 bg-[#151B26] text-[#F2F5FA]"
                  : "border-white/8 bg-transparent text-[#9AA4B4] hover:border-white/20 hover:text-[#F2F5FA]"
              }`}
            >
              {w}
            </button>
          ))}
        </div>
      </div>

      {exhibits.length === 0 ? (
        <div className="my-16 rounded-[2px] border border-white/10 bg-[#10141C] p-12 text-center">
          <p className="text-base font-medium text-[#F2F5FA]">No exhibits match the active filters.</p>
          <p className="mt-1 text-sm text-[#9AA4B4]">Reset the search query or select All Solved above.</p>
          <button
            type="button"
            onClick={() => {
              onWingChange("All Wings");
              onStatusChange("all");
              onQueryChange("");
            }}
            className="mt-5 rounded-full border border-white/15 bg-[#151B26] px-4 py-2 text-xs font-medium text-[#F2F5FA] hover:border-[#3B82F6]"
          >
            Reset Filters
          </button>
        </div>
      ) : (
        <div className="mt-8 grid grid-cols-1 sm:grid-cols-2 lg:grid-cols-3 xl:grid-cols-4 gap-6">
          {exhibits.map((ex) => (
            <ExhibitCard key={ex.id} exhibit={ex} onSelect={onSelectExhibit} />
          ))}
        </div>
      )}
    </section>
  );
}
