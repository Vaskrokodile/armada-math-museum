import { useMemo } from "react";
import katex from "katex";

interface DisplayEquationProps {
  latex: string;
  className?: string;
}

export function DisplayEquation({ latex, className = "" }: DisplayEquationProps) {
  const html = useMemo(() => {
    try {
      return katex.renderToString(latex, {
        displayMode: true,
        throwOnError: false,
        strict: false,
      });
    } catch {
      return katex.renderToString(String.raw`\text{Equation formatting unavailable}`, {
        displayMode: true,
        throwOnError: false,
      });
    }
  }, [latex]);

  return (
    <div
      className={`formal-plaque overflow-x-auto text-[14px] sm:text-[15px] text-[#F2F5FA] ${className}`}
      dangerouslySetInnerHTML={{ __html: html }}
    />
  );
}

interface MathProseProps {
  text: string;
  className?: string;
}

export function MathProse({ text, className = "" }: MathProseProps) {
  const parts = useMemo(() => {
    // Split on display $$...$$, inline $...$, and inline `code`
    const tokens: Array<{ kind: "text" | "math" | "display" | "code"; value: string }> = [];
    const regex = /\$\$([^$]+)\$\$|\$([^$\n]+)\$|`([^`]+)`/g;
    let lastIndex = 0;
    let match: RegExpExecArray | null;
    while ((match = regex.exec(text)) !== null) {
      if (match.index > lastIndex) {
        tokens.push({ kind: "text", value: text.slice(lastIndex, match.index) });
      }
      if (match[1] !== undefined) {
        tokens.push({ kind: "display", value: match[1] });
      } else if (match[2] !== undefined) {
        tokens.push({ kind: "math", value: match[2] });
      } else if (match[3] !== undefined) {
        tokens.push({ kind: "code", value: match[3] });
      }
      lastIndex = regex.lastIndex;
    }
    if (lastIndex < text.length) {
      tokens.push({ kind: "text", value: text.slice(lastIndex) });
    }
    return tokens;
  }, [text]);

  return (
    <div className={`text-[15px] leading-relaxed text-[#9AA4B4] max-w-[65ch] space-y-2 ${className}`}>
      <p>
        {parts.map((tok, i) => {
          if (tok.kind === "text") {
            return <span key={i}>{tok.value}</span>;
          }
          if (tok.kind === "code") {
            return (
              <code
                key={i}
                className="rounded-[2px] border border-white/10 bg-[#151B26] px-1.5 py-0.5 font-mono text-[13px] text-[#E2E8F0]"
              >
                {tok.value}
              </code>
            );
          }
          const rendered = katex.renderToString(tok.value, {
            displayMode: tok.kind === "display",
            throwOnError: false,
            strict: false,
          });
          if (tok.kind === "display") {
            return (
              <span
                key={i}
                className="block my-3 overflow-x-auto"
                dangerouslySetInnerHTML={{ __html: rendered }}
              />
            );
          }
          return (
            <span
              key={i}
              className="mx-0.5 inline-block align-baseline text-[#F2F5FA]"
              dangerouslySetInnerHTML={{ __html: rendered }}
            />
          );
        })}
      </p>
    </div>
  );
}
