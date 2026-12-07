import { useCallback, useEffect, useMemo, useState } from "react";
import rawExhibits from "./data/exhibits.json";
import type { Exhibit, WingName } from "./types/exhibit";
import { Navbar } from "./components/Navbar";
import { HeroSection } from "./components/HeroSection";
import { GalleryGrid, type StatusFilter } from "./components/GalleryGrid";
import { ExhibitDetail } from "./components/ExhibitDetail";
import { MuseumCanvas } from "./three/MuseumCanvas";

const EXHIBITS = rawExhibits as Exhibit[];

declare global {
  interface Window {
    __renderExhibit?: (slug: string) => Promise<boolean>;
    __exhibitsCount?: number;
  }
}

function SnapshotBooth() {
  const initialExhibit = EXHIBITS[0];

  const handleReady = useCallback(
    (renderFn: (ex: Exhibit) => Promise<void>) => {
      window.__exhibitsCount = EXHIBITS.length;
      window.__renderExhibit = async (slug: string) => {
        const found = EXHIBITS.find((e) => e.slug === slug);
        if (!found) return false;
        await renderFn(found);
        return true;
      };
    },
    []
  );

  return (
    <div className="w-[800px] h-[600px] bg-[#F3F3F1]">
      <MuseumCanvas
        exhibit={initialExhibit}
        interactive={false}
        snapshotMode={true}
        onSnapshotReady={handleReady}
      />
    </div>
  );
}

function parseSlugFromHash(): string | null {
  const h = window.location.hash;
  if (h.startsWith("#/exhibit/")) {
    return decodeURIComponent(h.slice("#/exhibit/".length));
  }
  return null;
}

export function App() {
  const isSnapshot = useMemo(
    () => new URLSearchParams(window.location.search).get("snapshot") === "1",
    []
  );

  const [selectedSlug, setSelectedSlug] = useState<string | null>(() => parseSlugFromHash());
  const [wingFilter, setWingFilter] = useState<"All Wings" | WingName>("All Wings");
  const [statusFilter, setStatusFilter] = useState<StatusFilter>("all");
  const [query, setQuery] = useState("");

  useEffect(() => {
    const onHashChange = () => {
      setSelectedSlug(parseSlugFromHash());
    };
    window.addEventListener("hashchange", onHashChange);
    return () => window.removeEventListener("hashchange", onHashChange);
  }, []);

  if (isSnapshot) {
    return <SnapshotBooth />;
  }

  const navigateTo = (slug: string | null) => {
    if (slug) {
      window.location.hash = `#/exhibit/${encodeURIComponent(slug)}`;
      setSelectedSlug(slug);
    } else {
      window.location.hash = "#/";
      setSelectedSlug(null);
    }
  };

  const counts = {
    merged: EXHIBITS.filter((e) => e.status === "merged").length,
    open_pr: EXHIBITS.filter((e) => e.status === "open_pr").length,
    claimed: EXHIBITS.filter((e) => e.claimedElsewhere).length,
    unclaimed: EXHIBITS.filter((e) => !e.claimedElsewhere && e.status === "archived").length,
  };

  const spotlightIds = [
    "wpc-yang-mills-existence-and-mass-gap.R1.H1",
    "WeighingMatrix.weighing_matrix_conjecture.R2.H1",
    "Erdos101.erdos_101.R34.H1",
    "mse-69325",
    "BergeFulkersonConjecture.berge_fulkerson_conjecture.R1.H2.R1.H1",
    "AlgebraicNormality.irrational_algebraic_absolutely_normal.R1.H3.R1.H1",
  ];
  const spotlightExhibits = spotlightIds
    .map((id) => EXHIBITS.find((e) => e.id === id))
    .filter((x): x is Exhibit => Boolean(x));

  const filteredExhibits = EXHIBITS.filter((ex) => {
    if (wingFilter !== "All Wings" && ex.wing !== wingFilter) return false;
    if (statusFilter === "merged" && ex.status !== "merged") return false;
    if (statusFilter === "open_pr" && ex.status !== "open_pr") return false;
    if (statusFilter === "claimed" && !ex.claimedElsewhere) return false;
    if (statusFilter === "unclaimed" && (ex.claimedElsewhere || ex.status !== "archived")) return false;
    if (query.trim()) {
      const q = query.trim().toLowerCase();
      return (
        ex.title.toLowerCase().includes(q) ||
        ex.id.toLowerCase().includes(q) ||
        ex.catalogNumber.toLowerCase().includes(q) ||
        ex.wing.toLowerCase().includes(q) ||
        ex.source.toLowerCase().includes(q)
      );
    }
    return true;
  });

  const activeIdx = selectedSlug ? EXHIBITS.findIndex((e) => e.slug === selectedSlug) : -1;
  const activeExhibit = activeIdx >= 0 ? EXHIBITS[activeIdx] : null;

  return (
    <div className="min-h-[100dvh] flex flex-col bg-white text-[#111111]">
      <Navbar
        totalCount={EXHIBITS.length}
        mergedCount={counts.merged}
        onNavigateHome={() => navigateTo(null)}
        onJumpFilter={(filter) => {
          navigateTo(null);
          setStatusFilter(filter === "merged" ? "merged" : "all");
          setTimeout(() => {
            document.getElementById("gallery-controls")?.scrollIntoView({ behavior: "smooth" });
          }, 80);
        }}
      />

      <div className="flex-1">
        {activeExhibit ? (
          <ExhibitDetail
            exhibit={activeExhibit}
            prevExhibit={activeIdx > 0 ? EXHIBITS[activeIdx - 1] : null}
            nextExhibit={activeIdx < EXHIBITS.length - 1 ? EXHIBITS[activeIdx + 1] : null}
            onBack={() => navigateTo(null)}
            onSelectExhibit={(slug) => navigateTo(slug)}
          />
        ) : (
          <>
            <HeroSection
              spotlightExhibits={spotlightExhibits}
              onExploreCollection={() => {
                document.getElementById("gallery-controls")?.scrollIntoView({ behavior: "smooth" });
              }}
              onFilterMerged={() => {
                setStatusFilter("merged");
                document.getElementById("gallery-controls")?.scrollIntoView({ behavior: "smooth" });
              }}
              onOpenExhibit={(slug) => navigateTo(slug)}
            />

            <GalleryGrid
              exhibits={filteredExhibits}
              allExhibitsCount={EXHIBITS.length}
              counts={counts}
              wingFilter={wingFilter}
              onWingChange={setWingFilter}
              statusFilter={statusFilter}
              onStatusChange={setStatusFilter}
              query={query}
              onQueryChange={setQuery}
              onSelectExhibit={(slug) => navigateTo(slug)}
            />
          </>
        )}
      </div>

      <footer className="border-t border-[#E2E2DF] bg-white py-8">
        <div className="mx-auto flex max-w-[1400px] flex-col sm:flex-row items-start sm:items-center justify-between gap-4 px-6 sm:px-10 text-xs text-[#525252]">
          <span>Armada Museum — 126 Formal Lean 4 Exhibits (Zero sorry)</span>
          <span className="font-mono">
            {counts.merged} Merged · {counts.open_pr} Open PR · {counts.claimed} Claimed · {counts.unclaimed} Unclaimed
          </span>
        </div>
      </footer>
    </div>
  );
}

export default App;
