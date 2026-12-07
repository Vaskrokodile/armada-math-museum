import { ArrowUpRight } from "@phosphor-icons/react";
import type { Exhibit } from "../types/exhibit";
import { StatusBadge } from "./StatusBadge";

interface ExhibitCardProps {
  exhibit: Exhibit;
  onSelect: (slug: string) => void;
}

export function ExhibitCard({ exhibit, onSelect }: ExhibitCardProps) {
  return (
    <article className="group">
      <button
        type="button"
        onClick={() => onSelect(exhibit.slug)}
        className="flex w-full flex-col text-left focus:outline-none focus-visible:ring-1 focus-visible:ring-[#111111]"
      >
        <div className="relative aspect-[4/3] w-full overflow-hidden bg-[#F3F3F1]">
          <img
            src={exhibit.imagePath}
            alt={`3D sculpture representation of ${exhibit.title}`}
            loading="lazy"
            className="h-full w-full object-cover transition-transform duration-500 group-hover:scale-[1.035]"
          />
          <div className="absolute bottom-2.5 right-2.5 opacity-0 group-hover:opacity-100 transition-opacity bg-white px-2.5 py-1 text-[11px] font-medium text-[#111111] inline-flex items-center gap-1 border border-[#111111]/15">
            <span>Enter Room</span>
            <ArrowUpRight size={11} weight="bold" />
          </div>
        </div>

        <div className="mt-3 border-t border-[#E2E2DF] pt-2.5">
          <div className="flex items-center justify-between gap-2">
            <span className="font-mono text-[11px] text-[#525252]">
              {exhibit.catalogNumber}
            </span>
            <StatusBadge status={exhibit.status} claimedElsewhere={exhibit.claimedElsewhere} />
          </div>

          <h3 className="mt-1.5 text-[15px] font-medium leading-snug text-[#111111] group-hover:text-[#D9381E] transition-colors line-clamp-2">
            {exhibit.title}
          </h3>

          <div className="mt-2 flex items-center justify-between text-[11px] text-[#737373]">
            <span className="truncate">{exhibit.wing}</span>
            <span className="font-mono shrink-0">{exhibit.lineCount}L · {exhibit.source}</span>
          </div>
        </div>
      </button>
    </article>
  );
}
