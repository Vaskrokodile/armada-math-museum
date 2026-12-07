import { ArrowUpRight } from "@phosphor-icons/react";

interface NavbarProps {
  totalCount: number;
  mergedCount: number;
  onNavigateHome: () => void;
  onJumpFilter: (filter: "all" | "merged") => void;
}

export function Navbar({ totalCount, mergedCount, onNavigateHome, onJumpFilter }: NavbarProps) {
  return (
    <header className="sticky top-0 z-40 h-16 border-b border-white/8 bg-[#090B0F]/90 backdrop-blur-md">
      <div className="mx-auto flex h-full max-w-[1400px] items-center justify-between px-5 sm:px-8">
        <button
          type="button"
          onClick={onNavigateHome}
          className="inline-flex items-center gap-3 text-left group"
        >
          <svg
            width="24"
            height="24"
            viewBox="0 0 24 24"
            fill="none"
            aria-hidden="true"
            className="text-[#3B82F6] shrink-0"
          >
            <rect x="2" y="2" width="20" height="20" rx="2" stroke="currentColor" strokeWidth="1.5" />
            <path d="M7 16L12 7L17 16H7Z" stroke="#F2F5FA" strokeWidth="1.5" strokeLinejoin="round" />
          </svg>
          <span className="font-semibold tracking-tight text-sm sm:text-base text-[#F2F5FA] whitespace-nowrap">
            Armada Mathematical Museum
          </span>
        </button>

        <nav className="hidden md:flex items-center gap-7 text-sm text-[#9AA4B4]">
          <button
            type="button"
            onClick={() => onJumpFilter("all")}
            className="hover:text-[#F2F5FA] transition-colors whitespace-nowrap"
          >
            Collection ({totalCount})
          </button>
          <button
            type="button"
            onClick={() => onJumpFilter("merged")}
            className="hover:text-[#F2F5FA] transition-colors whitespace-nowrap"
          >
            Merged ({mergedCount})
          </button>
          <a
            href="#wings-section"
            onClick={(e) => {
              e.preventDefault();
              onNavigateHome();
              setTimeout(() => {
                document.getElementById("gallery-controls")?.scrollIntoView({ behavior: "smooth" });
              }, 60);
            }}
            className="hover:text-[#F2F5FA] transition-colors whitespace-nowrap"
          >
            Museum Wings
          </a>
        </nav>

        <a
          href="https://github.com/Vaskrokodile/armada-math-museum"
          target="_blank"
          rel="noreferrer"
          className="inline-flex items-center gap-1.5 rounded-full border border-white/15 bg-[#10141C] px-3.5 py-1.5 text-xs font-medium text-[#F2F5FA] hover:border-[#3B82F6]/60 transition-colors whitespace-nowrap"
        >
          <span>Archive Repo</span>
          <ArrowUpRight size={14} weight="bold" />
        </a>
      </div>
    </header>
  );
}
