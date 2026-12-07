import { ArrowUpRight } from "@phosphor-icons/react";
import type { Exhibit } from "../types/exhibit";
import { StatusBadge } from "./StatusBadge";

interface ExhibitCardProps {
  exhibit: Exhibit;
  onSelect: (slug: string) => void;
}

export function ExhibitCard({ exhibit, onSelect }: ExhibitCardProps) {
  return (
    <article className="group flex flex-col overflow-hidden rounded-[2px] border border-white/8 bg-[#10141C] hover:border-[#3B82F6]/60 transition-colors">
      <button
        type="button"
        onClick={() => onSelect(exhibit.slug)}
        className="flex h-full flex-col text-left focus:outline-none focus-visible:ring-2 focus-visible:ring-[#3B82F6]"
      >
        <div className="relative aspect-[4/3] w-full overflow-hidden border-b border-white/8 bg-[#0C1018]">
          <img
            src={exhibit.imagePath}
            alt={`3D sculpture representation of ${exhibit.title}`}
            loading="lazy"
            className="h-full w-full object-cover transition-transform duration-500 group-hover:scale-[1.03]"
          />
          <div className="absolute top-3 left-3">
            <span className="rounded-[2px] border border-white/15 bg-[#090B0F]/85 px-2 py-0.5 font-mono text-[11px] font-medium text-[#CBD5E1] backdrop-blur-sm">
              {exhibit.catalogNumber}
            </span>
          </div>
          <div className="absolute top-3 right-3">
            <StatusBadge status={exhibit.status} claimedElsewhere={exhibit.claimedElsewhere} />
          </div>
        </div>

        <div className="flex flex-1 flex-col justify-between p-4">
          <div>
            <div className="flex items-center justify-between gap-2 text-[11px] font-mono text-[#60A5FA]">
              <span className="truncate">{exhibit.wing}</span>
              <span className="shrink-0 text-[#9AA4B4]">{exhibit.source}</span>
            </div>
            <h3 className="mt-1.5 text-[15px] font-semibold leading-snug text-[#F2F5FA] group-hover:text-[#93C5FD] transition-colors line-clamp-2">
              {exhibit.title}
            </h3>
          </div>

          <div className="mt-4 flex items-center justify-between border-t border-white/8 pt-3 text-xs text-[#9AA4B4]">
            <span className="font-mono">{exhibit.lineCount} lines</span>
            <span className="inline-flex items-center gap-1 font-medium text-[#F2F5FA] group-hover:text-[#60A5FA] transition-colors">
              <span>Inspect Exhibit</span>
              <ArrowUpRight size={13} weight="bold" />
            </span>
          </div>
        </div>
      </button>
    </article>
  );
}
