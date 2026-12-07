import { ArrowUpRight } from "@phosphor-icons/react";

interface NavbarProps {
  totalCount: number;
  mergedCount: number;
  onNavigateHome: () => void;
  onJumpFilter: (filter: "all" | "merged") => void;
}

export function Navbar({ totalCount, mergedCount, onNavigateHome, onJumpFilter }: NavbarProps) {
  return (
    <header className="sticky top-0 z-40 h-[72px] bg-white/95 backdrop-blur-sm">
      <div className="mx-auto flex h-full max-w-[1400px] items-center justify-between px-6 sm:px-10">
        <button
          type="button"
          onClick={onNavigateHome}
          className="font-medium tracking-[0.04em] text-sm uppercase text-[#111111] hover:opacity-70 transition-opacity whitespace-nowrap"
        >
          Armada Museum
        </button>

        <nav className="flex items-center gap-1 sm:gap-2 rounded-sm bg-[#F2F2F0] px-2 sm:px-3 py-1.5 text-xs text-[#262626]">
          <button
            type="button"
            onClick={() => onJumpFilter("all")}
            className="px-2.5 py-1 hover:text-[#111111] transition-colors whitespace-nowrap"
          >
            Exhibitions ({totalCount})
          </button>
          <button
            type="button"
            onClick={() => onJumpFilter("merged")}
            className="px-2.5 py-1 hover:text-[#111111] transition-colors whitespace-nowrap"
          >
            Merged · {mergedCount}
          </button>
          <a
            href="#gallery-controls"
            onClick={(e) => {
              e.preventDefault();
              onNavigateHome();
              setTimeout(() => {
                document.getElementById("gallery-controls")?.scrollIntoView({ behavior: "smooth" });
              }, 60);
            }}
            className="hidden sm:inline-block px-2.5 py-1 hover:text-[#111111] transition-colors whitespace-nowrap"
          >
            Wings
          </a>
          <a
            href="https://github.com/Vaskrokodile/armada-math-museum"
            target="_blank"
            rel="noreferrer"
            className="inline-flex items-center gap-1 px-2.5 py-1 text-[#111111] font-medium hover:text-[#D9381E] transition-colors whitespace-nowrap"
          >
            <span>Archive Repo</span>
            <ArrowUpRight size={12} weight="bold" />
          </a>
        </nav>
      </div>
    </header>
  );
}
